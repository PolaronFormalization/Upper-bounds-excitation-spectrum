# Lean 4 upper bounds on the excitation spectrum of the strongly coupled polaron

[![Lean verification](https://github.com/PolaronFormalization/Upper-bounds-excitation-spectrum/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/PolaronFormalization/Upper-bounds-excitation-spectrum/actions/workflows/verify.yml)

This Lean 4 and Mathlib project proves upper bounds on the min–max levels of
the Fröhlich Hamiltonian at fixed total momentum. Both public theorems are in
[ExcitationUpperBound/Main.lean](ExcitationUpperBound/Main.lean).
The argument follows the parabolic estimate in Theorem 2.4, equation (2.27), of
David Mitrouskas and Robert Seiringer,
[Ubiquity of bound states for the strongly coupled polaron](https://arxiv.org/abs/2211.03606).

## Hamiltonian and theorem

We use the strong-coupling normalization of the
[lower-bound project](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum)
throughout. In these units

$$
H_\alpha(P)=(P-P_f)^2+\alpha^{-2}N-\alpha^{-1}\Phi(\widehat v),
\qquad \widehat v(k)=\frac{1}{(2\pi)^{3/2}|k|}.
$$

The [shared definition](StrongCoupling/Hamiltonian/Fiber.lean) gives
`fiberLevel α hα P n`, the level obtained with trial spaces of complex dimension
$n$. The [form comparison](ExcitationUpperBound/Fiber/Comparison.lean) transports
the singular spatial form used in the trial calculation to the momentum
representation. It preserves the ambient Fock norm. No choice of coordinates
or Hilbert basis appears in either public statement.

For each $n\geq 1$ and $\varepsilon>0$, there are $C>0$ and $A\geq1$ such that
for every $\alpha\geq A$ and $\lVert P\rVert\leq \sqrt{2M}\,\alpha$,

$$
\mu_n(H_\alpha(P))
\leq e^{\mathrm{Pek}}+\alpha^{-2}(c_{\mathrm{Bog}}+\Lambda_{n-1})
+\frac{\lVert P\rVert^2}{2M\alpha^4}
+C\alpha^{-5/2+\varepsilon}.
$$

* `ExcitationUpperBound.excitation_upper_bound` gives the estimate on this momentum ball.
* `ExcitationUpperBound.excitation_upper_bound_zero` specializes it to $P=0$.

Both use the index convention of `ExcitationLowerBound.excitation_lower_bound`.
The ground state corresponds to $n=1$ and occupation index $0$.
The constants may depend on $n$ and $\varepsilon$. They are uniform in $P$
and $\alpha$ in the stated region.

**Scope.** The paper states (2.27) for every momentum. This project retains
the momentum restriction of the supplied variational proof. The extension
outside the ball, the essential-spectrum threshold, and the count of discrete
eigenvalues in Theorem 1.2 are separate results.

## Main theorem in Lean

```lean
open StrongCoupling.Hamiltonian StrongCoupling.MinMax

theorem excitation_upper_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
        ∀ P : Fock.Momentum, ‖P‖ ≤ Real.sqrt (2 * StrongCoupling.Pekar.landauPekarMass) * α →
          fiberLevel α hα P n ≤
            StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
              (StrongCoupling.Pekar.bogoliubovCorrection +
                StrongCoupling.Bogoliubov.occupationLevel (n - 1)) +
              ‖P‖ ^ 2 / (2 * α ^ 4 * StrongCoupling.Pekar.landauPekarMass) +
              C * α ^ ((-5 / 2 : ℝ) + ε)
```

## The Hessian is 1 − K

$K$ denotes the compact field response, defined by the Gram form of the
reduced electron response. The field Hessian is $H^{\mathrm{Pek}}=1-K$.
On the three translation modes $K$ has eigenvalue $1$ and the Hessian
has eigenvalue $0$. On an internal mode with response eigenvalue $\kappa_j$,
the frequency is $\omega_j=\sqrt{1-\kappa_j}$. Thus

$$
c_{\mathrm{Bog}}=\tfrac12\operatorname{Tr}(\sqrt{1-K}-1)
=-\tfrac32+\tfrac12\sum_j(\omega_j-1).
$$

The [cutoff construction](ExcitationUpperBound/Bogoliubov/Cutoff/CutoffResponse.lean)
uses $A_L=A C_L\Pi_1$, where $\Pi_1$ projects off translations and $\Pi_0=1-\Pi_1$.
On the full space $K_L=\Pi_0+A_L^*A_L$. The identity
$1-K_L=\Pi_1-A_L^*A_L$ explains why the projected expressions in the trial
estimates retain all three zero modes.

| Quantity | Shared definition | Comparison with the spatial calculation |
| --- | --- | --- |
| Pekar energy | `StrongCoupling.Pekar.massEnergy 1` | [massEnergy_eq](ExcitationUpperBound/PekarEnergy.lean) |
| Field Hessian | `StrongCoupling.Pekar.hessian` | [responseOperator_eq and hessian_eq](ExcitationUpperBound/ExcitationEnergies.lean) |
| Complex field Hessian | `StrongCoupling.Pekar.complexHessian` | [complexHessian_eq and complexHessianSquareRoot_sq](ExcitationUpperBound/ComplexHessian.lean) |
| Quantum correction | `StrongCoupling.Pekar.bogoliubovCorrection` | [bogoliubovCorrection_eq](ExcitationUpperBound/ExcitationEnergies.lean) |
| Ordered excitations | `StrongCoupling.Bogoliubov.occupationLevel (n - 1)` | [occupationLevel_eq](ExcitationUpperBound/Bogoliubov/OccupationLevels.lean) |
| Landau–Pekar mass | $M=2\,\text{fieldTranslationGramConstant}=\tfrac23\lVert\nabla\varphi\rVert_2^2$ | [landauPekarMass_eq](ExcitationUpperBound/EffectiveMass.lean) |
| Variational level | `StrongCoupling.Hamiltonian.fiberLevel α hα P n` | [minmaxValue_eq_fiberLevel](ExcitationUpperBound/Fiber/Comparison.lean) |

## Mathematical guides

- [Classical Pekar theory](docs/CLASSICAL.md) covers the centered minimizer, the response operator and the Hessian.
- [Bogoliubov theory](docs/BOGOLIUBOV.md) explains the quadratic Hamiltonian, the translation modes and the ordered excitation energies.
- [Spatial coordinates](docs/SPATIAL.md) connects the momentum fiber to the corrected upper-bound trial space.

## Following the proof

The four Lake libraries follow the organization of the lower bound.
`MathPhys` and `Froehlich` provide the general theory and the physical model.
`StrongCoupling` supplies the common scaling, Pekar theory, Bogoliubov
occupations and spatial representation. `ExcitationUpperBound` contains the
trial-state construction, its estimates, and the comparison results above.
The namespaces `Spatial.Analysis` and `Spatial.Bosons` extend the shared
spatial representation.

1. Choose finitely many internal excitations with the [ordered occupations](StrongCoupling/Bogoliubov/Occupations.lean).
   The [cutoff selection](ExcitationUpperBound/Bogoliubov/Cutoff/CutoffTrialSelection.lean)
   constructs the finite squeezed states used for the trial space.
2. Form the [projected trial map](ExcitationUpperBound/Trial/PhysicalTrialMap.lean)
   from the product state and its reduced-inverse correction, $F_0-\alpha^{-1}F_1$.
   The [matched trial space](ExcitationUpperBound/Variational/MatchedTrialSpace.lean)
   controls its Gram form and dimension.
3. Expand the [centered energy](ExcitationUpperBound/Energy/CenteredTrialExpansion.lean).
   Estimate the [product](ExcitationUpperBound/Energy/Product/ProductEnergyEstimate.lean),
   [mixed](ExcitationUpperBound/Energy/Cross/CrossEnergyEstimate.lean), and
   [correction](ExcitationUpperBound/Energy/Correction/CorrectionEnergyEstimate.lean)
   terms separately.
4. Insert the [corrected numerator](ExcitationUpperBound/Energy/CorrectedNumerator.lean)
   into the [min–max argument](ExcitationUpperBound/Variational/MinMax.lean).
   Dividing by the Gaussian norm scale $\alpha^{-3}$ accounts for the change
   from the numerator error power $-11/2+\varepsilon$ to $-5/2+\varepsilon$.
5. [Conclude in spatial coordinates](ExcitationUpperBound/Variational/SpatialUpperBound.lean)
   and use the form and spectral comparisons in [Main.lean](ExcitationUpperBound/Main.lean).

See [the module map](docs/ModuleMap.csv) to locate a file from the original project,
and [the source notes](docs/Sources.md) for the exact revisions.

## Building and checking

The [verification workflow](.github/workflows/verify.yml) runs on pushes to
`main`, pull requests and manual runs. Each run checks the imports before
installing Lean, then builds all four libraries and audits the proofs. Download
`lean-verification` from the run summary to inspect the logs and JSON reports.

The [initial verification results](docs/Verification.md) record the local
build of the original upper-bound release. The badge above tracks the
current `main` branch.

Use Lean and Lake through elan, Git, and Python 3.11 or newer. Run the
following commands from the directory containing `lakefile.toml`.
The toolchain is Lean 4.36.0-rc2. The manifest pins Mathlib and its dependencies.

```sh
python3 scripts/verify.py --clean --fetch-cache
python3 scripts/verify.py --check-report
```

The first command clears the local project build directory, fetches the
required Mathlib cache, builds all four libraries, tests the [Hessian and
normalization examples](verification/Examples.lean), checks the two public
statements and audits the transitive axioms of the project declarations.
The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
Logs and source fingerprints go to `.lake/verification/`. The second command
compares the current inputs with a successful full report.

For quicker work after setup, use the following commands individually.

```sh
python3 scripts/verify.py --static
lake build +ExcitationUpperBound.Main
lake build
lake env lean verification/Main.lean
```

The offline static check covers source imports, cycles, umbrella coverage and
forbidden proof tokens. Lean checks the proofs during the build. The last
command prints the two public statements and their axiom dependencies after a
full build. The source archive omits compiler binaries and all local caches.
