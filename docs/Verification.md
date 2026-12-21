# Verification of the reorganized project

Lean 4.36.0-rc2 built all four libraries from the reorganized
source tree. The verification run began on 2026-12-20 UTC. The project build
directory was initially empty. Independent parts were compiled in stages,
and Lake reused the checked objects in the final full build.

| Check | Result |
| --- | --- |
| Source imports, coverage, cycles and proof tokens | Passed for 2,290 library modules |
| Lake build | All four library targets passed |
| Hessian and normalization examples | Passed |
| Public statements | Both theorems passed |
| Transitive axiom audit | Passed for 42,975 project declarations |
| Allowed foundational axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Build input comparison | All checked files matched the successful local report |

[Theorems.txt](../verification/Theorems.txt) contains Lean's printed statements
and axiom lists. [Audit.json](../verification/Audit.json) contains the module
list and declaration count from the full transitive audit. Some imported and
migrated files produce style, deprecation and module-system warnings.

## Dependency resolution

The build used local copies of the dependencies extracted from the GitHub
source archives for the revisions in the manifest, with Mathlib's build cache.
The local test manifest pointed Lake at those directories. For portability,
the archive ships the Git manifest from the lower-bound project. The revisions
match those used in the test. The complete released tree passed the offline
source checks. A fresh network installation using Git was not tested here.

[SourceHashes.sha256](../verification/SourceHashes.sha256) lists the archive's
Lean sources, verification scripts, toolchain and Lake configuration. The
manifest hash refers to the distributed Git manifest. Run the following in
the extracted project directory on a system with GNU coreutils to compare
the extracted sources to that list.

```sh
sha256sum -c verification/SourceHashes.sha256
```

For a new independent build and axiom audit follow the [build instructions](../README.md).
The verifier writes each run's own fingerprints under `.lake/verification/`.
