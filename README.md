# Lean 4: Upper bounds on the excitation spectrum of the strongly coupled polaron

[![Lean verification](https://github.com/PolaronFormalization/Upper-bounds-excitation-spectrum/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/PolaronFormalization/Upper-bounds-excitation-spectrum/actions/workflows/verify.yml)

A Lean 4 / Mathlib formalization of two-term upper bounds on the min–max values of
the Fröhlich fiber Hamiltonian at fixed total momentum in the strong-coupling
limit. The proof follows the parabolic estimate in Theorem 2.4 of

> D. Mitrouskas and R. Seiringer, *Ubiquity of bound states for the strongly coupled polaron*, [arXiv:2211.03606](https://arxiv.org/abs/2211.03606).

The formalization also includes results from the following papers, as establihsed previously in the companion [lower-bound project](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum).

> E. H. Lieb, *Existence and Uniqueness of the Minimizing Solution of Choquard's Nonlinear Equation*, Stud. Appl. Math. **57** (1977), 93–105, [doi:10.1002/sapm197757293](https://doi.org/10.1002/sapm197757293).

> E. Lenzmann, *Uniqueness of Ground States for Pseudorelativistic Hartree Equations*, Analysis & PDE **2** (2009), [doi:10.2140/apde.2009.2.1](https://doi.org/10.2140/apde.2009.2.1).

## Main theorem

We consider the Fröhlich fiber Hamiltonian for $P\in\mathbb R^3$

$$
H_\alpha(P)=(P-P_f)^2+\alpha^{-2}N-\alpha^{-1}\Phi(\widehat v),
\qquad \widehat v(k)=\frac{1}{(2\pi)^{3/2}|k|},\qquad \alpha>0.
$$

The Hamiltonian is defined as a self-adjoint operator through its
quadratic form.

We prove the following theorem.

For every $n\geq 1$ and $\varepsilon>0$ there exist constants $C>0$ and
$\alpha_0\geq1$ such that, for all $\alpha\geq\alpha_0$ and all
$P\in\mathbb R^3$ with $\lVert P\rVert\leq\sqrt{2M_{\mathrm{LP}}}\,\alpha$,

$$
\mu_n(H_\alpha(P))\leq e^{\mathrm{Pek}}+\alpha^{-2}(c_{\mathrm{Bog}}+\Lambda_n)
+\frac{\lVert P\rVert^2}{2M_{\mathrm{LP}}\alpha^4}
+C\alpha^{-5/2+\varepsilon}.
$$

Here $\mu_n$ denotes the $n$th min–max value, $e^{\mathrm{Pek}}$ is the classical Pekar energy, $c_{\mathrm{Bog}}$ is the Bogoliubov quantum correction to the ground-state energy, and $\Lambda_n$ are the internal quadratic excitation energies below one, ordered increasingly and counted with multiplicity, starting from $\Lambda_1=0$.

The Landau–Pekar mass is 

$$M_{\mathrm{LP}}=\tfrac23\lVert\nabla\phi\rVert_2^2,$$

where $\phi$ is the minimizing Pekar field. At $P=0$ the momentum term
vanishes, giving the upper bound in the same notation as in [lower-bound project](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum)

The paper numbers levels starting at zero. Here the index $n$ is the
dimension of the trial space, so level $n$ corresponds to index $n-1$
in the paper. The constants may depend on $n$ and $\varepsilon$.

The present formalization covers the parabolic upper bounds for momenta $\lVert P\rVert\leq\sqrt{2M_{\mathrm{LP}}}\,\alpha$. It does not cover the 

- The extension to all momenta
- The threshold of the essential-spectrum
- The eigenvalue count in Theorem 1.2.

## Selected formalized results

The following table lists selected results formalized in addition to the main theorem.

| Result | Lean declarations |
| --- | --- |
| Existence and uniqueness of Pekar minimizers, modulo translations and the electron phase (Lieb) | [`joint_minimizer_iff`](StrongCoupling/Classical/GroundState.lean#L51) |
| Quadratic lower bounds on the Pekar energy excess in terms of the distance to the minimizer manifold | [`global_electron_stability`](StrongCoupling/Classical/Stability/Global.lean#L64); [`global_field_stability`](StrongCoupling/Classical/Stability/Field.lean#L236) |
| Nondegeneracy of the Choquard linearization (Lenzmann), characterization of the kernel of the Hessian and spectral gap | [`unitLinearizedForm_kernel_iff`](StrongCoupling/Classical/Hessian/UnitKernel.lean#L200); [`hessian_kernel_eq_translationSpace`](StrongCoupling/Classical/Hessian/Gap.lean#L204); [`hessian_complement_gap`](StrongCoupling/Classical/Hessian/Gap.lean#L314) |
| Bogoliubov transformation, unitary diagonalization and identification of the quadratic min–max values | [`bogoliubov_transformation`](StrongCoupling/Bogoliubov/Canonical.lean#L52); [`diagonalization`](StrongCoupling/Bogoliubov/Diagonalization.lean#L78); [`quadratic_levels`](StrongCoupling/Bogoliubov/Levels.lean#L40) |
| Equality of the spatial and momentum fiber forms and their min–max values | [`fiberHamiltonianForm_eq_pullback` and `minmaxValue_eq_fiberLevel`](ExcitationUpperBound/Fiber/Comparison.lean) |
| Identification of the real and complex Hessians with the shared operators | [`hessian_eq`](ExcitationUpperBound/ExcitationEnergies.lean), [`complexHessian_eq`](ExcitationUpperBound/ComplexHessian.lean) |
| Preservation of the three translation modes under the ultraviolet cutoff | [`cutoffFieldHessian_translation`](ExcitationUpperBound/Bogoliubov/Cutoff/CutoffResponse.lean) |
| Construction and norm estimates for the trial space | [`exists_matched_trial_space`](ExcitationUpperBound/Variational/MatchedTrialSpace.lean) |
| Energy estimate for the corrected trial state | [`correctedNumerator_bound`](ExcitationUpperBound/Energy/CorrectedNumerator.lean) |

## Source structure

The four main directories correspond to the four Lean libraries.

| Directory | Mathematical content |
| --- | --- |
| [`MathPhys/`](MathPhys) | General analysis and mathematical quantum field theory. |
| [`Froehlich/`](Froehlich) | Construction and properties of the Fröhlich Hamiltonians. |
| [`StrongCoupling/`](StrongCoupling) | Additional general analysis and reusable classical and quantum strong-coupling theory. |
| [`ExcitationUpperBound/`](ExcitationUpperBound) | Additional estimates and the proof of the upper-bound theorem. |

The first two directories contain a fixed copy of the corresponding
sources from [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).

The third directory is shared with the lower-bound project. The [source notes](docs/Sources.md) give the exact revisions. For more detail see the guides to
[Pekar theory](docs/CLASSICAL.md), [Bogoliubov theory](docs/BOGOLIUBOV.md)
and [spatial coordinates](docs/SPATIAL.md).

<details>
<summary><strong>Mathematical contents of MathPhys/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Operators](MathPhys/Analysis/Operators) | Unbounded operators, adjoints, self-adjointness and resolvents. |
| [Forms](MathPhys/Analysis/Forms) | Quadratic forms, representation theorems and associated operators. |
| [Spectral](MathPhys/Analysis/Spectral) | Spectra, eigenvalues, spectral bounds and ground-state energies. |
| [Fourier](MathPhys/Analysis/Fourier), [Measure](MathPhys/Analysis/Measure), [Series](MathPhys/Analysis/Series), [Spaces](MathPhys/Analysis/Spaces) | Auxiliary results in functional analysis and integration theory. |
| [Fock](MathPhys/QFT/Fock) | Bosonic Fock space, creation and annihilation operators, fields, second quantization and Weyl operators. |
| [ParticleField](MathPhys/QFT/ParticleField) | Particle-field Hilbert spaces, kinetic energies and the Lee–Low–Pines transformation. |

</details>

<details>
<summary><strong>Mathematical contents of Froehlich/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [FormFactor](Froehlich/FormFactor), [Interaction](Froehlich/Interaction) | Fröhlich form factors, ultraviolet cutoffs and interaction estimates. |
| [Full](Froehlich/Full) | Construction of the full Hamiltonian in position and momentum space, operator domains and cutoff convergence. |
| [Fiber](Froehlich/Fiber) | Construction of the fiber Hamiltonians, operator domains, spectral properties and cutoff convergence. |
| [Gross](Froehlich/Gross) | Estimates and identities for the Gross transformation. |
| [Decomposition](Froehlich/Decomposition), [DirectIntegral](Froehlich/DirectIntegral) | Fiber decomposition of the full Hamiltonian. |
| [Coupling](Froehlich/Coupling) | Nonnegative and signed coupling conventions and their equivalence. |

</details>

<details>
<summary><strong>Mathematical contents of StrongCoupling/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Analysis](StrongCoupling/Analysis) | Sobolev spaces, Riesz potentials, compactness, spectral theory, harmonic oscillators and min–max principles. |
| [Classical](StrongCoupling/Classical) | Pekar functionals, minimizers, regularity, uniqueness, stability, electronic spectral theory and Hessian. |
| [Fock](StrongCoupling/Fock), [Hamiltonian](StrongCoupling/Hamiltonian) | Fock-space dilations, occupation representations, quadratic forms and strong-coupling Hamiltonians. |
| [Bogoliubov](StrongCoupling/Bogoliubov) | Quadratic Hamiltonian, Bogoliubov transformation, unitary diagonalization and occupation energies. |
| [Localization](StrongCoupling/Localization), [Spatial](StrongCoupling/Spatial) | Number localization, Fourier representations, spatial Fock-space and configuration-space estimates. |

</details>

<details>
<summary><strong>Mathematical contents of ExcitationUpperBound/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Analysis](ExcitationUpperBound/Analysis), [Pekar](ExcitationUpperBound/Pekar) | Regularity, decay, the reduced inverse and response estimates. |
| [Fiber](ExcitationUpperBound/Fiber), [Fock](ExcitationUpperBound/Fock) | Form domains, Fourier transport and Weyl operators. |
| [Bogoliubov](ExcitationUpperBound/Bogoliubov) | Cutoff modes, squeezing and occupation energies. |
| [Trial](ExcitationUpperBound/Trial) | Momentum dressing, projection and Gram estimates. |
| [Energy](ExcitationUpperBound/Energy) | Product, mixed and correction terms in the energy expansion. |
| [Variational](ExcitationUpperBound/Variational), [Main.lean](ExcitationUpperBound/Main.lean) | Rayleigh quotient bounds, min–max argument and main theorems. |

</details>

## The main theorem in Lean

The main result is formalized in
[`ExcitationUpperBound.excitation_upper_bound`](ExcitationUpperBound/Main.lean).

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

The quantifiers put `n` and `ε` before `C` and `A`. The estimate is
uniform in `α` and `P` in the stated region. The proof argument `hα`
supplies the positivity required by `fiberLevel`.
The same file contains [`excitation_upper_bound_zero`](ExcitationUpperBound/Main.lean),
obtained by setting `P = 0`.

### Hamiltonian

The expression `fiberLevel α hα P n` denotes the $n$th min–max value
of the fiber Hamiltonian $H_\alpha(P)$, as explained in the next subsection.

For the construction of $H_\alpha(P)$, we use the fiber Hamiltonian
already defined in [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary)
and transform it to the present strong-coupling units by a unitary dilation and
an overall energy rescaling.

In [`StrongCoupling/Hamiltonian/Fiber.lean`](StrongCoupling/Hamiltonian/Fiber.lean),
the Hamiltonian is defined by

```lean
variable (α : ℝ) (hα : 0 < α) (P : Fock.Momentum)

def fiber : Fock.Space →ₗ.[ℂ] Fock.Space :=
  ((α⁻¹ ^ 2 : ℝ) : ℂ) •
    (Froehlich.Signed.Fiber.hamiltonian (signedCoupling α) (α • P)).unitaryConj
      (Fock.dilation α hα)
```

Here [`Fock.Momentum`](MathPhys/QFT/Fock/Configuration.lean) is the
three-dimensional Euclidean space and
[`Fock.Space`](MathPhys/QFT/Fock/Basic.lean) is the bosonic Fock space over
$L^2(\mathbb R^3;\mathbb C)$. The notation `→ₗ.[ℂ]` denotes a complex-linear
operator with a specified domain, not necessarily defined on the entire
Hilbert space.

The declaration [`Froehlich.Signed.Fiber.hamiltonian`](Froehlich/Coupling/Fiber.lean)
represents the fiber Hamiltonian in the original units of PolaronLibrary,

$$
H_g^{\mathrm{lib}}(P)=(P-P_f)^2+N+\Phi(v_g),
\qquad v_g(k)=\frac{g}{|k|}.
$$

The coupling parameter is chosen in
[`StrongCoupling/Hamiltonian/Scaling.lean`](StrongCoupling/Hamiltonian/Scaling.lean)
as

```lean
def signedCoupling (α : ℝ) : ℝ := -(Real.sqrt α * fourierConstant)
```

where [`fourierConstant_eq`](StrongCoupling/Hamiltonian/Scaling.lean)
identifies `fourierConstant` with $(2\pi)^{-3/2}$. The one-phonon
dilation `momentumDilation` and its
[second quantization](StrongCoupling/Fock/Dilation.lean)
implement the scaling transformation

$$
g_\alpha=-\frac{\sqrt\alpha}{(2\pi)^{3/2}},
\qquad
(D_\alpha f)(k)=\alpha^{3/2}f(\alpha k).
$$

Thus the definition of `fiber α hα P` corresponds to

$$
H_\alpha(P)=
\alpha^{-2}\Gamma(D_\alpha)
H_{g_\alpha}^{\mathrm{lib}}(\alpha P)
\Gamma(D_\alpha)^*.
$$

In particular, $\alpha^2 H_\alpha(P)$ is unitarily equivalent to
$H_{g_\alpha}^{\mathrm{lib}}(\alpha P)$.

The corresponding quadratic form is obtained by applying the same
transformations to the quadratic form of the [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary) Hamiltonian.

```lean
def fiberForm : CoerciveForm (Froehlich.Fiber.EnergySpace (α • P)) Fock.Space :=
  scaleEnergy ((Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)).unitaryTransport
    (Fock.dilation α hα)) (α⁻¹ ^ 2) (by positivity)
```

The theorem [`fiberForm_operator`](StrongCoupling/Hamiltonian/Fiber.lean)
establishes that its associated operator is precisely `fiber`, and
[`fiber_isSelfAdjoint`](StrongCoupling/Hamiltonian/Fiber.lean) proves
its self-adjointness.

The form domain and the explicit expression for the quadratic form
are established in
[`fiberForm_domain_eq_energyDomain`](StrongCoupling/Hamiltonian/FiberIdentity.lean)
and
[`fiberForm_diagonal`](StrongCoupling/Hamiltonian/FiberIdentity.lean),
respectively. These results identify the rescaled operator with the
Hamiltonian in the statement of the main theorem,

$$
H_\alpha(P)=(P-P_f)^2+\alpha^{-2}N-\alpha^{-1}\Phi(\widehat v),
\qquad
\widehat v(k)=\frac{1}{(2\pi)^{3/2}|k|},
$$

where the singular interaction is understood in the quadratic-form sense.

For the arguments involving phonon configurations in position space,
the quadratic form is transported by the second-quantized inverse
Fourier transform in
[`StrongCoupling/Hamiltonian/PositionForm.lean`](StrongCoupling/Hamiltonian/PositionForm.lean).
The theorem `positionForm_level` establishes equality of the min–max
values in the two representations.

A guide to reading the Lean declarations for the original Hamiltonian
construction is provided in the README of
[PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).

### Min–max values

The min–max values of the fiber Hamiltonian are defined in
[`StrongCoupling/Hamiltonian/Fiber.lean`](StrongCoupling/Hamiltonian/Fiber.lean) by

```lean
def fiberLevel (n : ℕ) : ℝ := embeddedValue (fiberForm α hα P) n
```

The declaration `embeddedValue` in
[`MinMax/Embedded.lean`](StrongCoupling/Analysis/MinMax/Embedded.lean)
is defined by

```lean
def embeddedValue (q : CoerciveForm Q H) (n : ℕ) : ℝ := value (ambientForm q) n
```

Here `CoerciveForm Q H` represents a closed quadratic form in energy
coordinates `Q`, with a continuous injective embedding into the ambient
Hilbert space `H`. The declaration `ambientForm q` transfers the form
to its [form domain](MathPhys/Analysis/Forms/Coercive.lean) in `H`,
so that trial vectors are normalized with respect to the ambient
Hilbert-space norm.

The variational construction is given in
[`MinMax/Basic.lean`](StrongCoupling/Analysis/MinMax/Basic.lean).

```lean
def unitEnergySet (q : Form E) (V : Submodule ℂ E) : Set ℝ :=
  (fun u : V => diagonal q (u : E)) '' sphere (0 : V) 1

noncomputable def rayleighSup (q : Form E)
    (V : Submodule ℂ E) : ℝ := sSup (unitEnergySet q V)

def trialSubspaces (n : ℕ) : Set (Submodule ℂ E) :=
  {V | FiniteDimensional ℂ V ∧ Module.finrank ℂ V = n}

noncomputable def value (q : Form E) (n : ℕ) : ℝ :=
  sInf (rayleighSup q '' trialSubspaces (E := E) n)
```

Here `diagonal q u` gives the diagonal value $q(u,u)$ as a real number,
and `sSup` and `sInf` denote the supremum and infimum, respectively.
Thus, for $n\geq1$, `fiberLevel α hα P n` represents the min–max value

```math
\mu_n(H_\alpha(P))=
\inf_{\substack{V\subset Q(H_\alpha(P))\\ \dim_{\mathbb C}V=n}}
\sup_{\substack{u\in V\\ \lVert u\rVert_{\mathcal F}=1}}
q_{\alpha,P}[u],
```

where $Q(H_\alpha(P))$ is the form domain and
$\lVert\cdot\rVert_{\mathcal F}$ is the Fock-space norm.

For the upper bound, [`minmaxValue_eq_fiberLevel`](ExcitationUpperBound/Fiber/Comparison.lean)
identifies the spatial trial-space calculation with this variational value.
The Fourier isometry preserves the ambient Fock norm at every momentum.
The restriction on $P$ enters the estimates for the trial states.

### Pekar energy

The Pekar energy is defined in
[`Classical/Functional/Basic.lean`](StrongCoupling/Classical/Functional/Basic.lean) by

```lean
def optimalField (u : WeakSpace 1) : L²₃ :=
  densityField (u.val (MultiIndex.zero 1)) (memLp_six u)

def electronEnergy (u : WeakSpace 1) : ℝ :=
  gradientNorm u ^ 2 - ‖optimalField u‖ ^ 2

def massEnergy (m : ℝ) : ℝ :=
  sInf (electronEnergy '' {u : WeakSpace 1 | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = m})
```

Here [`WeakSpace 1`](StrongCoupling/Analysis/Sobolev/WeakGraph.lean)
represents $H^1(\mathbb R^3)$ as the closed graph of the weak derivatives.
The expression `u.val (MultiIndex.zero 1)` extracts the electron wave
function itself, where [`MultiIndex.zero`](StrongCoupling/Analysis/Sobolev/WeakGraph.lean)
is the zero multi-index.
The declaration [`gradientNorm`](StrongCoupling/Analysis/Sobolev/Embedding.lean)
gives the $L^2$ norm of the gradient, and the theorem
[`optimalField_ae`](StrongCoupling/Classical/Functional/Basic.lean)
identifies `optimalField u` almost everywhere with $v*|u|^2$, where
$v(x)=1/(2\pi^2|x|^2)$.

The theorem
[`electronEnergy_eq_coulomb`](StrongCoupling/Classical/Functional/Basic.lean)
identifies `electronEnergy` with the Pekar–Choquard functional

$$
\mathcal K(u)=\int|\nabla u(x)|^2\ dx
-\frac{1}{4\pi}\iint\frac{|u(x)|^2|u(y)|^2}{|x-y|}\ dx\ dy.
$$

Thus `massEnergy 1` is the Pekar energy

```math
e^{\mathrm{Pek}}=
\inf_{\substack{u\in H^1(\mathbb R^3)\\ \lVert u\rVert_2=1}}
\mathcal K(u).
```

The Pekar field functional is defined in
[`Classical/Functional/FieldEnergy.lean`](StrongCoupling/Classical/Functional/FieldEnergy.lean)
as `fieldEnergy`. Its infimum is identified with the Pekar energy by

```lean
theorem sInf_fieldEnergy : sInf (Set.range fieldEnergy) = massEnergy 1
```

The equality [`massEnergy_eq`](ExcitationUpperBound/PekarEnergy.lean)
identifies the energy used in the trial construction with this infimum at every mass.

### Hessian and Bogoliubov correction

Let $\psi$ denote the centered positive Pekar electron minimizer and
$\phi=v*\psi^2$ the corresponding field minimizer. These are defined
as `centeredMinimizer` and `centeredField` in
[`Minimizers/Centered.lean`](StrongCoupling/Classical/Minimizers/Centered.lean).

For a real field $\eta$, we write $V_\eta=-2v*\eta$.
The shifted electronic Hamiltonian and the orthogonal projection
onto the complement of its ground state are

$$
A_{\mathrm{el}}=-\Delta+V_\phi-3e^{\mathrm{Pek}},
\qquad Q=I-|\psi\rangle\langle\psi|.
$$

The electronic ground-state eigenvalue before shifting is
$3e^{\mathrm{Pek}}$, as established by
[`minimizer_multiplier`](StrongCoupling/Classical/Functional/Virial.lean)
using the Pekar virial identity.

At the centered minimizer, the declaration
[`electronForm`](StrongCoupling/Classical/Electron/GroundState.lean)
represents the quadratic form of $A_{\mathrm{el}}$.

```lean
def electronForm (u h : WeakSpace 1) : ℝ :=
  gradientNorm h ^ 2 - 3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
    2 * ⟪optimalField u, optimalField h⟫_ℝ
```

Using the electronic spectral gap, the reduced inverse

$$
R=Q(A_{\mathrm{el}}|_{\psi^\perp})^{-1}Q
$$

is constructed variationally as
[`reducedInverseH1`](StrongCoupling/Classical/Electron/Response.lean).
Its defining weak equation is established in `reducedInverseH1_spec`.
The electronic response `electronResponse η` represents
$RQ(V_\eta\psi)$, as shown by
[`electronResponse_apply`](StrongCoupling/Classical/Hessian/Operator/Definition.lean).

The operator $K$ on real $L^2(\mathbb R^3)$ is characterized by

$$
\langle\eta,K\zeta\rangle
=\langle Q(V_\eta\psi),RQ(V_\zeta\psi)\rangle.
$$

In [`Hessian/Operator/Definition.lean`](StrongCoupling/Classical/Hessian/Operator/Definition.lean),
this operator is denoted by `responseOperator`, with the defining
identity

```lean
lemma responseOperator_gram (η ζ : F) :
    ⟪η, responseOperator ζ⟫_ℝ =
      (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
        (electronResponse η) (electronResponse ζ)).re
```

Here `F` denotes real $L^2(\mathbb R^3)$ and `electronSesq` is the
sesquilinear electronic form. The identity
[`hessian_electron_square`](StrongCoupling/Classical/Hessian/Operator/Definition.lean)
completes the square in the electronic perturbation and shows that
the resulting quadratic form in the field perturbation $\eta$ is
$\langle\eta,(1-K)\eta\rangle$. The Pekar Hessian is consequently defined by

```lean
def hessian : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - responseOperator
```

Here `ContinuousLinearMap.id ℝ F` denotes the identity operator on
the real field space `F`.
The complexification of this operator is `complexHessian`
(see [`hessian_complexification`](StrongCoupling/Classical/Hessian/SquareRoot.lean)).
Its positive square root is constructed using the Hessian eigenbasis in
[`Hessian/SquareRoot.lean`](StrongCoupling/Classical/Hessian/SquareRoot.lean).

```lean
def complexHessianSquareRoot : L²₃ →L[ℂ] L²₃ :=
  hessianComplexBasis.weightedDiagonal (hessianRootWeights ℂ)
```

The square and positivity results characterize this operator as $\sqrt{1-K}$.

```lean
theorem complexHessianSquareRoot_sq :
    complexHessianSquareRoot.comp complexHessianSquareRoot = complexHessian

lemma complexHessianSquareRoot_positive : complexHessianSquareRoot.IsPositive
```

The Bogoliubov quantum correction to the ground state energy is defined in
[`Hessian/Trace.lean`](StrongCoupling/Classical/Hessian/Trace.lean) by

```lean
def bogoliubovCorrection : ℝ :=
  -(1/2 : ℝ) * ((ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace).toReal
```

This represents the finite trace

$$
c_{\mathrm{Bog}}=\frac12\mathrm{Tr}(\sqrt{1-K}-1).
$$

Finiteness of the trace is established by
[`response_and_defect_traces_finite`](StrongCoupling/Classical/Hessian/Trace.lean#L185),
and the corresponding series representation by
[`bogoliubovCorrection_eq_series`](StrongCoupling/Classical/Hessian/Trace.lean).

The [cutoff construction](ExcitationUpperBound/Bogoliubov/Cutoff/CutoffResponse.lean)
uses $A_L=A C_L\Pi_1$, where $\Pi_1$ projects off translations and $\Pi_0=1-\Pi_1$.
On the full space $K_L=\Pi_0+A_L^*A_L$. The identity
$1-K_L=\Pi_1-A_L^*A_L$ explains why the projected expressions in the trial
estimates retain all three zero modes.

### Internal excitation energies

The kernel of the Pekar Hessian is

$$
\ker(1-K)=\mathrm{span} \lbrace \partial_1\phi,\partial_2\phi,\partial_3\phi \rbrace,
$$

as characterized in
[`hessian_kernel_eq_translationSpace`](StrongCoupling/Classical/Hessian/Gap.lean).
The internal one-particle space is the orthogonal complement of this
kernel.

In [`Hessian/Eigenbasis.lean`](StrongCoupling/Classical/Hessian/Eigenbasis.lean),
the restriction of $K$ to the internal space and its eigenvalues
are defined by

```lean
abbrev internalFieldSpace := hessianTranslationSpaceᗮ

def internalResponseOperator : internalFieldSpace →L[ℝ] internalFieldSpace :=
  responseOperator.restrict internalFieldSpace_invariant

def internalResponseEigenvalue : ℕ → ℝ :=
  PositiveCompactEigenfamily.valueSequence
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective internalFieldSpace_not_finiteDimensional
```

The general spectral construction in
[`Spectral/OrderedEigenbasis.lean`](StrongCoupling/Analysis/Spectral/OrderedEigenbasis.lean)
gives a complete orthonormal eigenbasis with eigenvalues in nonincreasing
order. The eigenvector relation
[`internalResponseOperator_basis`](StrongCoupling/Classical/Hessian/Eigenbasis.lean)
identifies `internalResponseEigenvalue j` with the internal eigenvalue
$\kappa_j$ of $K$, where

$$
1>\kappa_0\geq\kappa_1\geq\cdots>0,
\qquad \kappa_j\longrightarrow0.
$$

The internal frequencies are defined in
[`Hessian/SquareRoot.lean`](StrongCoupling/Classical/Hessian/SquareRoot.lean)
by

```lean
def internalModeFrequency (n : ℕ) : ℝ :=
  Real.sqrt (1-internalResponseEigenvalue n)
```

Thus $\nu_j=(1-\kappa_j)^{1/2}$ are the eigenvalues of the positive
square root of the Hessian restricted to the internal space.

The internal excitation energies are constructed in
[`Bogoliubov/Occupations.lean`](StrongCoupling/Bogoliubov/Occupations.lean).

```lean
abbrev Occupation := ℕ →₀ ℕ

def occupationEnergy (m : Occupation) : ℝ :=
  m.sum (fun j k => internalModeFrequency j * k)

def occupationLevel (n : ℕ) : ℝ :=
  occupationEnergy (orderedOccupation n)
```

The type `Occupation` consists of finitely supported sequences of
bosonic occupation numbers $m=(m_j)_{j\geq0}$, with excitation energies

$$
E(m)=\sum_{j\geq0}m_j\nu_j.
$$

The recursive construction `orderedOccupation` successively selects
an occupation of least energy below one among the unused occupations.
The properties of this enumeration are established by

```lean
theorem orderedOccupationLevels_spec :
    Function.Injective orderedOccupation ∧
    (∀ m, occupationEnergy m < 1 ↔
      ∃ n, orderedOccupation n = m) ∧
    Monotone occupationLevel ∧ occupationLevel 0 = 0 ∧
    occupationLevel 1 = internalHessianFrequency ∧
    (∀ n, occupationLevel n < 1) ∧
    Tendsto occupationLevel atTop (nhds 1)
```

Thus `occupationLevel` enumerates the internal excitation energies
below one in nondecreasing order, counting multiplicities.
Since the enumeration starts at zero, `occupationLevel (n - 1)`
represents $\Lambda_n$ in the main theorem.

### Landau–Pekar mass

By rotation invariance the three derivatives of $\phi$ are orthogonal
and have equal squared norm. Hence

$$
M_{\mathrm{LP}}=\frac23\sum_{j=1}^3\lVert\partial_j\phi\rVert_2^2
=2\lVert\partial_1\phi\rVert_2^2.
$$

In [`EffectiveMass.lean`](ExcitationUpperBound/EffectiveMass.lean) this gives

```lean
def landauPekarMass : ℝ := 2 * fieldTranslationGramConstant
```

The theorem `optimalField_eq` identifies the field used to construct the
trial states with the shared minimizing field. Differentiating its translation
orbit gives `fieldTranslationDerivative_eq` and then `landauPekarMass_eq`.

### Trial spaces and the energy estimate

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

## Build and verification

The entire formalization compiles without `sorry` or additional axioms.
The versions of Lean and Mathlib are specified in
[`lean-toolchain`](lean-toolchain) and
[`lake-manifest.json`](lake-manifest.json), respectively, to ensure reproducibility.

The verification checks every source module and audits every declaration
for its transitive axiom dependencies. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted.

With [elan](https://github.com/leanprover/elan), Git and Python 3.11 or newer installed, run

```sh
git clone https://github.com/PolaronFormalization/Upper-bounds-excitation-spectrum.git
cd Upper-bounds-excitation-spectrum
python3 scripts/verify.py --clean --fetch-cache
python3 scripts/verify.py --check-report
```

The verifier writes logs and the axiom audit to `.lake/verification/`.
The [initial verification report](docs/Verification.md) covers 2,290 modules and
42,975 declarations. For subsequent runs see [GitHub Actions](https://github.com/PolaronFormalization/Upper-bounds-excitation-spectrum/actions).

## License

[Apache 2.0](LICENSE). The shared mathematical exposition and source tables
are adapted from the [lower-bound README](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/blob/23984be392082b5866d8786d2ee1237983b26efc/README.md).
