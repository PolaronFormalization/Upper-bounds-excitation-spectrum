#!/usr/bin/env python3
"""Check source imports, umbrella coverage and proof tokens offline.

Adapted from PolaronFormalization/Lower-bounds-excitation-spectrum,
scripts/check_sources.py (Apache-2.0), for the upper-bound project.
"""
from __future__ import annotations

import graphlib
import hashlib
import json
import re
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
# The source tree uses one import per command, including public imports.
IMPORT = re.compile(r"(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w'.]+)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|unsafe)\b")
COMMENTS = re.compile(r'--[^\n]*|/\-|"(?:(?:\\.)|[^"\\])*"', re.S)
NESTING = re.compile(r"/-|-/")


def code(source: str) -> str:
    """Remove comment and string contents while retaining line positions."""
    chunks = []
    start = 0
    while (token := COMMENTS.search(source, start)):
        chunks.append(source[start:token.start()])
        end = token.end()
        if token.group() == "/-":
            depth = 1
            while depth:
                nested = NESTING.search(source, end)
                if not nested:
                    raise ValueError("Unclosed block comment")
                depth += 1 if nested.group() == "/-" else -1
                end = nested.end()
        chunks.append(" " + "\n" * source.count("\n", token.start(), end))
        start = end
    return "".join(chunks) + source[start:]


def snapshot() -> dict[str, str]:
    """Record the inputs to this run independently of any old verification."""
    files = [ROOT / f for f in CONFIG] + list((ROOT / "scripts").glob("*.py"))
    files.extend(ROOT.glob("*.lean"))
    for directory in ROOT.iterdir():
        if directory.is_dir() and not directory.name.startswith("."):
            files.extend(directory.rglob("*.lean"))
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(files)}


def check(files: dict[str, str]) -> tuple[list[str], list[str], list[str]]:
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text())
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    layers = [lib["name"] for lib in lake["lean_lib"]]
    if lake["name"] != manifest["name"]:
        raise ValueError("Package name mismatch between lakefile.toml and lake-manifest.json")
    rev = next((p.get("rev") for p in manifest["packages"] if p["name"] == "mathlib"), None)
    for dep in lake.get("require", []):
        if dep["name"] == "mathlib" and rev and dep.get("rev") != rev:
            raise ValueError("Mathlib revision mismatch between lakefile and manifest")

    graph = {}
    for file in files:
        if not file.endswith(".lean") or file.startswith("verification/"):
            continue
        path = ROOT / file
        name = file[:-5].replace("/", ".")
        if name.split(".")[0] not in layers or name in graph:
            raise ValueError(f"Unknown library or duplicate module for {path}")
        graph[name] = set()
        for number, raw in enumerate(code(path.read_text(encoding="utf-8")).splitlines(), 1):
            line = raw.strip()
            if match := IMPORT.fullmatch(line):
                graph[name].add(match[1])
            elif re.match(r"(?:(?:private|public|meta|all)\s+)*import\b", line):
                raise ValueError(f"Unexpected import syntax in {name}, line {number}")
            elif match := FORBIDDEN.search(line):
                raise ValueError(f"Forbidden token {match[0]} in {name}, line {number}")
    external = {"Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop"}
    for name, imports in graph.items():
        for dep in imports:
            if dep not in graph and dep.split(".")[0] not in external:
                raise ValueError(f"Unknown module {dep} imported by {name}")
    tuple(graphlib.TopologicalSorter(graph).static_order())
    seen = set()
    todo = layers.copy()
    while todo:
        node = todo.pop()
        if node not in seen:
            if node not in graph:
                raise ValueError(f"Missing library root {node}")
            seen.add(node)
            todo.extend(graph[node] & graph.keys())
    if graph.keys() - seen:
        raise ValueError("Missing from library roots: " + ", ".join(sorted(graph.keys() - seen)))
    cache = {d for deps in graph.values() for d in deps if d.split(".")[0] == "Mathlib"}
    print(f"Checked {len(graph)} modules in {len(layers)} libraries.")
    return layers, sorted(graph), sorted(cache)


if __name__ == "__main__":
    check(snapshot())
