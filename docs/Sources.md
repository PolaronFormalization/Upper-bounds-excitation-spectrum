# Sources and conventions

The Lake package uses fixed source copies in the style of the lower-bound
project. This keeps compatible versions of the shared theories together.
The imports in the upper-bound files use the original module names of these
libraries. The lower-bound theorem itself is independent of the upper-bound
proof and is omitted.

| Source | Revision | Use |
| --- | --- | --- |
| [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary/tree/c7a84b00f9cc8d619672bd958e0d71cddfafb420) | `c7a84b00f9cc8d619672bd958e0d71cddfafb420` | `MathPhys` and `Froehlich` |
| [Lower bounds](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/tree/23984be392082b5866d8786d2ee1237983b26efc) | `23984be392082b5866d8786d2ee1237983b26efc` | `StrongCoupling`, matching general libraries, dependency pins, and the basis for the verification scripts |
| [Weak coupling](https://github.com/PolaronFormalization/Absence-of-excited-eigenvalues-at-weak-coupling/tree/7225964a38d4ec085fe96d4533bbbe766830bd1f) | `7225964a38d4ec085fe96d4533bbbe766830bd1f` | Organization and naming reference |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/9bac2d0692944a775113f7c130fd5e5b4608a854) | `9bac2d0692944a775113f7c130fd5e5b4608a854` | Lake dependency |

The three shared Lean source trees and their root files are unchanged from
the cited lower-bound revision. The shared code carries the upstream
[Apache 2.0 license](../LICENSE). The verification scripts are adapted
to the four libraries and the two public upper-bound theorems. The
[GitHub Actions workflow](../.github/workflows/verify.yml) and the three
mathematical guides are adapted from the same lower-bound revision.

## Original upper-bound proof

The input was `PolaronUpperBound.zip` with SHA-256
`7ff4db366d57880ca68417cf3a444d9fd2b54ccccffb3c2fb40ca72008dcf21f`.

[ModuleMap.csv](ModuleMap.csv) records the disposition of the 1,549 original
library modules. It maps 1,288 to upper-bound modules and 258 to 173 shared
modules. Three auxiliary files became redundant with the shared oscillator
theory. The original audit entry points and historical build records are
excluded. The new scripts produce reports for the files they actually check.

The original theorem `Polaron.pekarFiberMinmax_parabolic_upper_bound` used
an occupation index and two Hilbert bases. Its spatial version is now
`Spatial.spatial_minMax_upper_bound`. The user-facing theorem
`ExcitationUpperBound.excitation_upper_bound` takes the trial dimension
and eliminates both basis parameters. It uses the same min–max value,
classical energy, quantum correction and ordering of occupations as the
lower bound. It also includes the momentum term and keeps the dependence
of the error constants on the level and the exponent.

The spatial estimates require explicit response columns, cutoff factors,
squeezing and Fourier calculations. Their constructions remain in the
upper-bound layer. The comparisons in `ExcitationEnergies.lean` identify
their field response and Hessian with the shared operators. The shared
ordering in `StrongCoupling.Bogoliubov` fixes the same choice among
occupations of equal energy.
