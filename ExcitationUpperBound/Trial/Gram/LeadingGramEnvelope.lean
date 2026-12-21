import ExcitationUpperBound.Trial.Gram.LeadingGramIdentity
import ExcitationUpperBound.Trial.Translation.TranslationVacuumKernel
import ExcitationUpperBound.Trial.KernelTranslationErrors
import ExcitationUpperBound.Analysis.Gaussian.GaussianPolynomialEnvelope

/-!
# Concrete envelope for the leading physical Gram error

The constants below record separately the translation interpolation, the
local internal Weyl error, the physical phase, and the electron envelope.
The final envelope has five integer Gaussian moments and an exterior L¹
tail. No pointwise Gram estimate is assumed.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace BigOperators

def pekarGramGaussianDecay (c p : ℝ) : ℝ :=
  min (pekarGaussianCoefficient / 2) (c * (1 - p))

theorem pekarGramGaussianDecay_pos {c p : ℝ} (hc : 0 < c) (hp : p < 1) :
    0 < pekarGramGaussianDecay c p :=
  lt_min (half_pos pekarGaussianCoefficient_pos) (mul_pos hc (sub_pos.mpr hp))

theorem pekarGramGaussianDecay_le_half (c p : ℝ) :
    pekarGramGaussianDecay c p ≤ pekarGaussianCoefficient / 2 := min_le_left _ _

theorem pekarGramGaussianDecay_le_interpolated (c p : ℝ) :
    pekarGramGaussianDecay c p ≤ c * (1 - p) := min_le_right _ _

theorem pekarGramGaussianDecay_le {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    pekarGramGaussianDecay c p ≤ c := by
  have h := pekarGramGaussianDecay_le_interpolated c p
  nlinarith [mul_nonneg hc hp]

def pekarGramExteriorRate (c : ℝ) : ℝ :=
  min c (pekarGaussianCoefficient / 2) * pekarTranslationVacuumRadius ^ 2

theorem pekarGramExteriorRate_pos {c : ℝ} (hc : 0 < c) : 0 < pekarGramExteriorRate c :=
  mul_pos (lt_min hc (half_pos pekarGaussianCoefficient_pos))
    (sq_pos_of_pos pekarTranslationVacuumRadius_pos)

def pekarGramTranslationCoefficient (A p α : ℝ) : ℝ :=
  (8 : ℝ) ^ (1 - p) * A ^ p * α ^ (-p)

def pekarLeadingGramErrorCoefficients (C A p α : ℝ) : Fin 5 → ℝ :=
  ![pekarGramTranslationCoefficient A p α,
    pekarGramTranslationCoefficient A p α * α + 2 * C * pekarMomentumTranslationNormConstant +
      pekarElectronTranslationConstant,
    C * (2 * pekarDerivativeNormSum 2 [] * α + pekarMomentumTranslationNormConstant ^ 2 / 2),
    4 * pekarPhaseCubicConstant * Real.sqrt (2 * landauPekarMass) * α,
    C * α ^ 2 * pekarSqueezedQuarticConstant]

theorem pekarGramTranslationCoefficient_nonneg {A α : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (p : ℝ) :
    0 ≤ pekarGramTranslationCoefficient A p α := by
  unfold pekarGramTranslationCoefficient
  positivity

theorem pekarLocalWeylErrorPolynomial_nonneg {α : ℝ} (hα : 0 ≤ α) (y : Spatial.EuclideanSpace3) :
    0 ≤ pekarLocalWeylErrorPolynomial α y := by
  unfold pekarLocalWeylErrorPolynomial
  positivity [pekarDerivativeNormSum_nonneg 2 [], pekarMomentumTranslationNormConstant_nonneg,
    pekarSqueezedQuarticConstant_nonneg]

theorem pekarLeadingGramErrorCoefficients_nonneg {C A α : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hα : 0 ≤ α) (p : ℝ) (k : Fin 5) :
    0 ≤ pekarLeadingGramErrorCoefficients C A p α k := by
  fin_cases k <;> dsimp [pekarLeadingGramErrorCoefficients] <;>
    positivity [pekarGramTranslationCoefficient_nonneg hA hα p,
      pekarDerivativeNormSum_nonneg 2 [], pekarMomentumTranslationNormConstant_nonneg,
      pekarSqueezedQuarticConstant_nonneg, pekarPhaseCubicConstant_nonneg,
      pekarElectronTranslationConstant_nonneg]

theorem pekarLeadingGramErrorPolynomial_expansion (C A p α d : ℝ) (y : Spatial.EuclideanSpace3) :
    gaussianPolynomialEnvelope (pekarLeadingGramErrorCoefficients C A p α) d α y =
      (pekarGramTranslationCoefficient A p α * (1 + α * ‖y‖) +
        C * pekarLocalWeylErrorPolynomial α y +
        4 * pekarPhaseCubicConstant * Real.sqrt (2 * landauPekarMass) * α * ‖y‖ ^ 3 +
        pekarElectronTranslationConstant * ‖y‖) * Real.exp (-d * α ^ 2 * ‖y‖ ^ 2) := by
  simp only [gaussianPolynomialEnvelope, Fin.sum_univ_succ, Fin.val_zero,
    Fin.val_succ, Fin.sum_univ_zero, add_zero, pekarLeadingGramErrorCoefficients,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    pekarLocalWeylErrorPolynomial]
  norm_num only
  ring

private theorem gaussian_rate_mono {d e α r : ℝ} (hde : d ≤ e) :
    Real.exp (-e * α ^ 2 * r ^ 2) ≤ Real.exp (-d * α ^ 2 * r ^ 2) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hde (sq_nonneg α)) (sq_nonneg r)]

theorem pekarPhysicalWeylPairing_norm {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarPhysicalWeylPairing b α P y u v‖ =
      ‖⟪u, fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ‖ := by
  rw [pekarPhysicalWeylPairing, inner_smul_right, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero, one_mul]

private theorem scalar_envelope_error (H K Z I : ℂ) {B L : ℝ}
    (hH : ‖H‖ ≤ 1) (hL : ‖H - 1‖ ≤ L) (hK : ‖K - Z * I‖ ≤ B) :
    ‖H * K - Z * I‖ ≤ B + L * ‖Z‖ * ‖I‖ := by
  have he : H * K - Z * I = H * (K - Z * I) + (H - 1) * (Z * I) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul]
  have hf := (mul_le_mul_of_nonneg_right hH (norm_nonneg (K - Z * I))).trans_eq (one_mul _)
  exact (add_le_add (hf.trans hK)
    (mul_le_mul_of_nonneg_right hL (mul_nonneg (norm_nonneg Z) (norm_nonneg I)))).trans_eq (by ring)

/-- Local estimate for the actual leading physical Gram kernel. The
number and translation bounds refer to the literal graph norms and
translation orbit of its two Fock vectors. -/
theorem pekarLeadingGramKernel_local_error {J K : Type*} {M : ℕ}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    {α c A C p : ℝ} (hα : 0 < α) (hc : 0 < c) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius)
    (hnumber : ‖v‖ ≤ C * ‖numberDomainEmbedding (1/2) (by norm_num) v‖)
    (htrans : ‖fockTranslation b₀ y (numberDomainEmbedding (1/2) (by norm_num) u) -
        numberDomainEmbedding (1/2) (by norm_num) u‖ ≤
      A * ‖y‖ * ‖numberDomainEmbedding (1/2) (by norm_num) u‖)
    (hkernel : ∀ z : Spatial.EuclideanSpace3,
      ‖⟪numberDomainEmbedding (1/2) (by norm_num) u,
        fockTranslation b₀ z (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) v))⟫_ℂ‖ ≤
        4 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
          ‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
          ‖numberDomainEmbedding (1/2) (by norm_num) v‖) :
    ‖pekarLeadingGramKernel b₀ α P
        (numberDomainEmbedding (1/2) (by norm_num) u)
        (numberDomainEmbedding (1/2) (by norm_num) v) y -
      (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) *
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ‖ ≤
      gaussianPolynomialEnvelope (pekarLeadingGramErrorCoefficients C A p α)
        (pekarGramGaussianDecay c p) α y *
        (‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
          ‖numberDomainEmbedding (1/2) (by norm_num) v‖) := by
  let U := numberDomainEmbedding (1/2) (by norm_num) u
  let V := numberDomainEmbedding (1/2) (by norm_num) v
  let N := ‖U‖ * ‖V‖
  let d := pekarGramGaussianDecay c p
  let E := Real.exp (-d * α ^ 2 * ‖y‖ ^ 2)
  let S := pekarGramTranslationCoefficient A p α
  let F := 4 * pekarPhaseCubicConstant * Real.sqrt (2 * landauPekarMass) * α * ‖y‖ ^ 3
  let Q := pekarLocalWeylErrorPolynomial α y
  let W := ⟪U, Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) V⟫_ℂ
  let Z : ℂ := Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2)
  let I := ⟪U, V⟫_ℂ
  have hN : 0 ≤ N := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQ : 0 ≤ Q := pekarLocalWeylErrorPolynomial_nonneg hα.le y
  have hS : 0 ≤ S := pekarGramTranslationCoefficient_nonneg hA hα.le p
  have hF : 0 ≤ F := by positivity [pekarPhaseCubicConstant_nonneg]
  have hmin : min (‖y‖ ^ 2) 1 = ‖y‖ ^ 2 := by
    apply min_eq_left
    have hy1 := hy.trans pekarTranslationVacuumRadius_le_one
    nlinarith [norm_nonneg y]
  have hdHalf := pekarGramGaussianDecay_le_half c p
  have hdc := pekarGramGaussianDecay_le hc.le hp
  have hdcp := pekarGramGaussianDecay_le_interpolated c p
  have hEc := gaussian_rate_mono (α := α) (r := ‖y‖) hdc
  have hEcp := gaussian_rate_mono (α := α) (r := ‖y‖) hdcp
  have hEHalf := gaussian_rate_mono (α := α) (r := ‖y‖) hdHalf
  have hEfull := gaussian_rate_mono (α := α) (r := ‖y‖)
    (hdHalf.trans (show pekarGaussianCoefficient / 2 ≤ pekarGaussianCoefficient by
      linarith [pekarGaussianCoefficient_pos]))
  have htp := pekarRelativeWeylKernel_translation_phase_error b₀ (c := c)
    hα.ne' hA hp hp1 P y U V htrans hkernel
  rw [hmin] at htp
  have hinterp : (A * ‖y‖) ^ p * (8 * Real.exp (-c * α ^ 2 * ‖y‖ ^ 2)) ^ (1 - p) ≤
      S * (1 + α * ‖y‖) * E := by
    apply (interpolated_translation_gaussian_polynomial hA hα (norm_nonneg y) hp hp1).trans
    exact mul_le_mul_of_nonneg_left hEcp (by positivity)
  have hphase : 4 * pekarPhaseCubicConstant * ‖P‖ * ‖y‖ ^ 3 *
      Real.exp (-c * α ^ 2 * ‖y‖ ^ 2) ≤ F * E := by
    have hcoef : 4 * pekarPhaseCubicConstant * ‖P‖ * ‖y‖ ^ 3 ≤ F := by
      have h := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ 4 * pekarPhaseCubicConstant * ‖y‖ ^ 3 by positivity [pekarPhaseCubicConstant_nonneg])
      dsimp only [F]
      nlinarith only [h]
    exact mul_le_mul hcoef hEc (Real.exp_pos _).le hF
  have htp' : ‖pekarPhysicalWeylPairing b₀ α P y U V - W‖ ≤
      (S * (1 + α * ‖y‖) + F) * E * N :=
    (htp.trans (mul_le_mul_of_nonneg_right (add_le_add hinterp hphase) hN)).trans_eq (by ring)
  have hw := pekarRelativeWeyl_local_gaussian_error b hb u v hu hv hα P y hP hy
  have hw' : ‖W - Z * I‖ ≤ C * Q * E * N := by
    apply hw.trans
    calc
      Q * Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) * ‖U‖ * ‖v‖ ≤
          Q * E * ‖U‖ * (C * ‖V‖) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEHalf hQ) (norm_nonneg U)) hnumber (norm_nonneg v) (by positivity)
      _ = C * Q * E * N := by dsimp only [N]; ring
  have hfield : ‖pekarPhysicalWeylPairing b₀ α P y U V - Z * I‖ ≤
      (S * (1 + α * ‖y‖) + F + C * Q) * E * N :=
    ((norm_sub_le_norm_sub_add_norm_sub _ W _).trans (add_le_add htp' hw')).trans_eq (by ring)
  have hweighted := scalar_envelope_error (pekarElectronAutocorrelation y)
    (pekarPhysicalWeylPairing b₀ α P y U V) Z I
    (pekarElectronAutocorrelation_norm_le y) (pekarElectronAutocorrelation_sub_one y) hfield
  have hZI : pekarElectronTranslationConstant * ‖y‖ * ‖Z‖ * ‖I‖ ≤
      pekarElectronTranslationConstant * ‖y‖ * E * N := by
    have hZ : ‖Z‖ = Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) := by
      dsimp only [Z]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hZ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hEfull (by positivity [pekarElectronTranslationConstant_nonneg]))
      (norm_inner_le_norm U V) (norm_nonneg I) (by positivity [pekarElectronTranslationConstant_nonneg])
  apply (hweighted.trans (add_le_add (le_refl _) hZI)).trans_eq
  rw [pekarLeadingGramErrorPolynomial_expansion]
  dsimp only [S, Q, F, E, N, U, V, d]
  ring

/-- Integrable exterior envelope; its exponential coefficient has a
fixed strictly positive rate. -/
def pekarGramTailEnvelope (c α : ℝ) (y : Spatial.EuclideanSpace3) : ℝ :=
  Real.exp (-pekarGramExteriorRate c * α ^ 2) *
    (4 * ‖pekarElectronAutocorrelation y‖ +
      Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2))

theorem pekarGramTailEnvelope_nonneg (c α : ℝ) (y : Spatial.EuclideanSpace3) :
    0 ≤ pekarGramTailEnvelope c α y := by unfold pekarGramTailEnvelope; positivity

/-- The exterior of the fixed translation neighborhood is exponentially
small in the actual Gram kernel. -/
theorem pekarLeadingGramKernel_exterior_error {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {α c : ℝ} (hc : 0 < c)
    (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace)
    (hy : pekarTranslationVacuumRadius ≤ ‖y‖)
    (hkernel : ‖⟪u, fockTranslation b (-y)
        (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ‖ ≤
      4 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * ‖u‖ * ‖v‖) :
    ‖pekarLeadingGramKernel b α P u v y -
      (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) * ⟪u, v⟫_ℂ‖ ≤
        pekarGramTailEnvelope c α y * (‖u‖ * ‖v‖) := by
  let e := pekarGramExteriorRate c
  let E := Real.exp (-e * α ^ 2)
  let G := Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2)
  have hr := pekarTranslationVacuumRadius_pos
  have hr1 := pekarTranslationVacuumRadius_le_one
  have hsq : pekarTranslationVacuumRadius ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith only [hy, hr]
  have hmin : pekarTranslationVacuumRadius ^ 2 ≤ min (‖y‖ ^ 2) 1 :=
    le_min hsq (by nlinarith only [hr.le, hr1])
  have hec : e ≤ c * min (‖y‖ ^ 2) 1 := by
    exact (mul_le_mul_of_nonneg_right (min_le_left c (pekarGaussianCoefficient / 2))
      (sq_nonneg pekarTranslationVacuumRadius)).trans
        (mul_le_mul_of_nonneg_left hmin hc.le)
  have hehalf : e ≤ (pekarGaussianCoefficient / 2) * ‖y‖ ^ 2 := by
    exact (mul_le_mul_of_nonneg_right (min_le_right c (pekarGaussianCoefficient / 2))
      (sq_nonneg pekarTranslationVacuumRadius)).trans
        (mul_le_mul_of_nonneg_left hsq (half_pos pekarGaussianCoefficient_pos).le)
  have hE : Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) ≤ E := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hec (sq_nonneg α)]
  have hG : Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) ≤ E * G := by
    rw [show E * G = Real.exp (-e * α ^ 2 +
      -(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) by
        dsimp only [E, G]; rw [Real.exp_add]]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hehalf (sq_nonneg α)]
  have hK : ‖pekarPhysicalWeylPairing b α P y u v‖ ≤ 4 * E * ‖u‖ * ‖v‖ := by
    rw [pekarPhysicalWeylPairing_norm]
    exact hkernel.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) (norm_nonneg u))
        (norm_nonneg v))
  have hZ : ‖(Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) * ⟪u, v⟫_ℂ‖ ≤
      E * G * (‖u‖ * ‖v‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul hG (norm_inner_le_norm u v) (norm_nonneg _) (by positivity)
  have hH := mul_le_mul_of_nonneg_left hK (norm_nonneg (pekarElectronAutocorrelation y))
  rw [← norm_mul] at hH
  exact ((norm_sub_le _ _).trans (add_le_add hH hZ)).trans_eq (by
    dsimp only [pekarGramTailEnvelope, E, G, e]
    ring)

/-- A complete global pointwise error for the original leading physical
Gram kernel. All electron, phase and field estimates have been discharged. -/
theorem pekarLeadingGramKernel_global_error {J K : Type*} {M : ℕ}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    {α c A C p : ℝ} (hα : 0 < α) (hc : 0 < c) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hnumber : ‖v‖ ≤ C * ‖numberDomainEmbedding (1/2) (by norm_num) v‖)
    (htrans : ∀ y, ‖fockTranslation b₀ y (numberDomainEmbedding (1/2) (by norm_num) u) -
        numberDomainEmbedding (1/2) (by norm_num) u‖ ≤
      A * ‖y‖ * ‖numberDomainEmbedding (1/2) (by norm_num) u‖)
    (hkernel : ∀ y z : Spatial.EuclideanSpace3,
      ‖⟪numberDomainEmbedding (1/2) (by norm_num) u,
        fockTranslation b₀ z (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) v))⟫_ℂ‖ ≤
        4 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
          ‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
          ‖numberDomainEmbedding (1/2) (by norm_num) v‖) (y : Spatial.EuclideanSpace3) :
    ‖pekarLeadingGramKernel b₀ α P
        (numberDomainEmbedding (1/2) (by norm_num) u)
        (numberDomainEmbedding (1/2) (by norm_num) v) y -
      (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) *
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ‖ ≤
      (gaussianPolynomialEnvelope (pekarLeadingGramErrorCoefficients C A p α)
        (pekarGramGaussianDecay c p) α y + pekarGramTailEnvelope c α y) *
        (‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
          ‖numberDomainEmbedding (1/2) (by norm_num) v‖) := by
  have hN : 0 ≤ ‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
      ‖numberDomainEmbedding (1/2) (by norm_num) v‖ := by positivity
  by_cases hy : ‖y‖ ≤ pekarTranslationVacuumRadius
  · exact (pekarLeadingGramKernel_local_error b₀ b hb u v hu hv hα hc hA hC hp hp1 P y hP hy
      hnumber (htrans y) (hkernel y)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (pekarGramTailEnvelope_nonneg c α y)) hN)
  · have h := pekarLeadingGramKernel_exterior_error b₀ hc P y
      (numberDomainEmbedding (1/2) (by norm_num) u)
      (numberDomainEmbedding (1/2) (by norm_num) v) (le_of_not_ge hy) (hkernel y (-y))
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hN
    apply le_add_of_nonneg_left
    unfold gaussianPolynomialEnvelope
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (pekarLeadingGramErrorCoefficients_nonneg hC hA hα.le p k) (by positivity)

end Spatial
