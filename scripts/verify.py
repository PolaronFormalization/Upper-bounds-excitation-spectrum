#!/usr/bin/env python3
"""Check all sources, build with Lake, and check transitive axioms (Python 3.11+)."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from check_sources import ROOT, check, snapshot

OUT = ROOT / ".lake/verification"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = ["ExcitationUpperBound.excitation_upper_bound",
            "ExcitationUpperBound.excitation_upper_bound_zero"]


def run(stage: str, *cmd: str) -> None:
    log = OUT / (stage + ".log")
    print(f"Running {' '.join(cmd[:3])} …  {log.relative_to(ROOT)}", flush=True)
    with log.open("w") as stream:
        proc = subprocess.run(cmd, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    if proc.returncode:
        tail = log.read_text(encoding="utf-8", errors="replace")[-1400:]
        raise ValueError(f"{stage} failed, see {log}\n{tail}")


def verify(args: argparse.Namespace, status: dict) -> None:
    files = snapshot()
    status["sha256"] = files
    layers, modules, mathlib = check(files)
    status.update(source_checks="passed", library_modules=len(modules),
                  lean_toolchain=(ROOT / "lean-toolchain").read_text().strip())
    if args.static:
        status["result"] = "source checks only"
        return
    if not shutil.which("lake"):
        raise ValueError("Lake is missing. Install the pinned Lean toolchain for full verification.")
    if args.clean:
        build = ROOT / ".lake/build"
        if build.is_symlink() or build.parent.is_symlink():
            raise ValueError("Expected local build directory, found a symbolic link")
        if build.is_dir():
            shutil.rmtree(build)
    audit = OUT / "audit.json"
    audit.unlink(missing_ok=True)
    if args.fetch_cache:
        run("cache", "lake", "exe", "cache", "get", *mathlib)
    run("build", "lake", "build", *layers)
    status["build"] = "passed"
    lean = ["lake", "env", "lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]
    run("examples", *lean, "verification/Examples.lean")
    status["examples"] = "passed"
    run("theorems", *lean, "verification/Main.lean")
    status["theorems"] = "passed"
    run("axioms", *lean, "--run", "verification/Axioms.lean", str(audit), *layers)
    actual = json.loads(audit.read_text())
    if (actual["status"] != "passed" or actual["allowed_axioms"] != ALLOWED
            or sorted(actual["modules"]) != modules or actual["source_modules"] != len(modules)
            or actual["main_theorems"] != THEOREMS or actual["declarations"] <= 0):
        raise ValueError("The audit does not match the project sources or the axiom policy")
    status.update(axioms="passed", declarations=actual["declarations"], main_theorems=THEOREMS,
                  allowed_axioms=ALLOWED)
    if snapshot() != files:
        raise ValueError("Project inputs changed during verification. Run again.")
    status["result"] = "passed"


def check_report(report: Path) -> None:
    record = json.loads(report.read_text())
    if record.get("result") != "passed":
        raise ValueError("No passing full verification recorded")
    expected = record["sha256"]
    current = snapshot()
    changed = sorted(k for k in expected.keys() | current.keys() if expected.get(k) != current.get(k))
    if changed:
        raise ValueError(f"{len(changed)} changed inputs, including {', '.join(changed[:5])}")
    print("The checked source files and build configuration match the successful report.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="source checks only, offline")
    parser.add_argument("--clean", action="store_true", help="remove local .lake/build before building")
    parser.add_argument("--fetch-cache", action="store_true", help="fetch imported Mathlib modules")
    parser.add_argument("--check-report", action="store_true", help="compare source fingerprints")
    args = parser.parse_args()
    if args.check_report and (args.static or args.clean or args.fetch_cache):
        parser.error("--check-report is a separate operation")
    if args.static and (args.fetch_cache or args.clean):
        parser.error("--static excludes --clean and --fetch-cache")
    out = OUT / ("static.json" if args.static else "result.json")
    if args.check_report:
        try:
            check_report(out)
        except (OSError, KeyError, ValueError) as error:
            sys.exit(str(error))
        return 0
    OUT.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    status = dict(started_utc=datetime.now(timezone.utc).isoformat(), options=vars(args),
                  result="running", source_checks="not run", build="not run",
                  examples="not run", theorems="not run", axioms="not run")
    out.write_text(json.dumps(status, indent=2) + "\n")
    try:
        verify(args, status)
    except (OSError, ValueError, KeyError) as error:
        status["result"] = "failed"
        status["error"] = str(error)
    out.write_text(json.dumps(status, indent=2) + "\n")
    print(json.dumps({k: v for k, v in status.items() if k != "sha256"}, indent=2))
    print(f"Report: {out.relative_to(ROOT)}")
    return int(status["result"] == "failed")


if __name__ == "__main__":
    sys.exit(main())
