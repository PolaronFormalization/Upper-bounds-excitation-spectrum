import ExcitationUpperBound.Trial.Gram.LeadingGramEnvelope
import ExcitationUpperBound.Trial.Gaussian.GaussianNormalization

/-! Integration of the concrete physical leading Gram error. -/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace BigOperators

/-- Explicit dimension-three Gaussian moments and the exponentially small
exterior contribution to the physical leading Gram error. -/
def pekarLeadingGramErrorBound (c C A p α : ℝ) : ℝ :=
  (∑ k : Fin 5, pekarLeadingGramErrorCoefficients C A p α k *
    (α ^ (3 + k.val))⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) k.val (pekarGramGaussianDecay c p)) +
  Real.exp (-pekarGramExteriorRate c * α ^ 2) *
    (4 * (∫ y, ‖pekarElectronAutocorrelation y‖) +
      (α ^ 3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient / 2))

private theorem halfGaussian_integrable {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2)) := by
  simpa only [neg_mul] using gaussian_norm_integrable (V := Spatial.EuclideanSpace3)
    (mul_pos (half_pos pekarGaussianCoefficient_pos) (sq_pos_of_pos hα))

theorem pekarGramTailEnvelope_integrable (c : ℝ) {α : ℝ} (hα : 0 < α) :
    Integrable (pekarGramTailEnvelope c α) volume :=
  ((pekarElectronAutocorrelation_integrable.norm.const_mul 4).add
    (halfGaussian_integrable hα)).const_mul _

theorem pekarGramTailEnvelope_integral (c : ℝ) {α : ℝ} (hα : 0 < α) :
    (∫ y, pekarGramTailEnvelope c α y) =
      Real.exp (-pekarGramExteriorRate c * α ^ 2) *
        (4 * (∫ y, ‖pekarElectronAutocorrelation y‖) +
          (α ^ 3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient / 2)) := by
  unfold pekarGramTailEnvelope
  rw [integral_const_mul, integral_add (pekarElectronAutocorrelation_integrable.norm.const_mul 4)
    (halfGaussian_integrable hα), integral_const_mul]
  have h := gaussianMoment_scaled (V := Spatial.EuclideanSpace3) 0
    (half_pos pekarGaussianCoefficient_pos) hα
  have he : (∫ y : Spatial.EuclideanSpace3,
      Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2)) =
      (α ^ 3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 (pekarGaussianCoefficient / 2) := by
    simpa [Spatial.EuclideanSpace3] using h
  rw [he]

/-- The leading Gaussian coefficient controls the actual polarized norm
of the original physical Bochner vectors. Every Gaussian, electron, phase
and relative-field estimate is already concrete in this theorem. -/
theorem pekarLeadingFiberProjection_gram_estimate {J K : Type*} {M : ℕ}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    {α c A C p : ℝ} (hα : 0 < α) (hc : 0 < c) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp1 : p < 1) (P : Spatial.EuclideanSpace3)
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
          ‖numberDomainEmbedding (1/2) (by norm_num) v‖) :
    ‖⟪pekarLeadingFiberProjection b₀ α P (numberDomainEmbedding (1/2) (by norm_num) u),
        pekarLeadingFiberProjection b₀ α P (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ -
      ((pekarGaussianNormalization / α ^ 3 : ℝ) : ℂ) *
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ‖ ≤
      pekarLeadingGramErrorBound c C A p α *
        (‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
          ‖numberDomainEmbedding (1/2) (by norm_num) v‖) := by
  let U := numberDomainEmbedding (1/2) (by norm_num) u
  let V := numberDomainEmbedding (1/2) (by norm_num) v
  let N := ‖U‖ * ‖V‖
  let a := pekarLeadingGramErrorCoefficients C A p α
  let d := pekarGramGaussianDecay c p
  let f : Spatial.EuclideanSpace3 → ℂ := fun y => pekarLeadingGramKernel b₀ α P U V y -
    (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) * ⟪U, V⟫_ℂ
  have hd : 0 < d := pekarGramGaussianDecay_pos hc hp1
  have hpoly := gaussianPolynomialEnvelope_integrable (V := Spatial.EuclideanSpace3) a hd hα
  have htail := pekarGramTailEnvelope_integrable c hα
  have hdom := (hpoly.add htail).mul_const N
  have hpoint : ∀ᵐ y, ‖f y‖ ≤
      (gaussianPolynomialEnvelope a d α y + pekarGramTailEnvelope c α y) * N :=
    Filter.Eventually.of_forall (pekarLeadingGramKernel_global_error b₀ b hb u v hu hv
      hα hc hA hC hp hp1.le P hP hnumber htrans hkernel)
  have h := norm_integral_le_of_norm_le hdom hpoint
  simp only [Pi.add_apply] at h
  have hfull : Integrable (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2)) := by
    simpa only [neg_mul] using gaussian_norm_integrable (V := Spatial.EuclideanSpace3)
      (mul_pos pekarGaussianCoefficient_pos (sq_pos_of_pos hα))
  have hcomplex := hfull.ofReal.mul_const (⟪U, V⟫_ℂ)
  have hfi : (∫ y, f y) =
      ⟪pekarLeadingFiberProjection b₀ α P U, pekarLeadingFiberProjection b₀ α P V⟫_ℂ -
        ((pekarGaussianNormalization / α ^ 3 : ℝ) : ℂ) * ⟪U, V⟫_ℂ := by
    calc
      _ = (∫ y, pekarLeadingGramKernel b₀ α P U V y) -
          (∫ y : Spatial.EuclideanSpace3,
            (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) * ⟪U, V⟫_ℂ) :=
        integral_sub (pekarLeadingGramKernel_integrable b₀ α P U V) hcomplex
      _ = _ := by
        rw [← pekarLeadingFiberProjection_inner, integral_mul_const, integral_complex_ofReal,
          pekarGaussian_integral α hα]
  have hpi : (∫ y : Spatial.EuclideanSpace3, gaussianPolynomialEnvelope a d α y) =
      ∑ k : Fin 5, a k * (α ^ (3 + k.val))⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) k.val d := by
    simpa [Spatial.EuclideanSpace3] using gaussianPolynomialEnvelope_integral (V := Spatial.EuclideanSpace3) a hd hα
  have hdi : (∫ y, (gaussianPolynomialEnvelope a d α y + pekarGramTailEnvelope c α y) * N) =
      pekarLeadingGramErrorBound c C A p α * N := by
    rw [integral_mul_const, integral_add hpoly htail, hpi, pekarGramTailEnvelope_integral c hα]
    rfl
  rw [hfi, hdi] at h
  exact h

end Spatial
