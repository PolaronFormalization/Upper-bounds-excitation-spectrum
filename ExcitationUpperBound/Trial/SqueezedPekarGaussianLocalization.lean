import ExcitationUpperBound.Trial.SqueezedPekarGaussianExponent
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalization

/-!
# Integrated localization for the concrete squeezed Pekar exponent

The separation constant is chosen from the already proved physical field
theorem. The Gaussian estimates below therefore have no unproved exponent
or localization hypothesis. A supplied measurable kernel only needs its
usual pointwise envelope and integrable weighted exterior envelope.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace BigOperators

/-- One fixed separation constant of the original Pekar translation orbit. -/
def pekarTranslationSeparationConstant : ℝ := pekarTranslationDefect_global_lower.choose

theorem pekarTranslationSeparationConstant_pos : 0 < pekarTranslationSeparationConstant :=
  pekarTranslationDefect_global_lower.choose_spec.1

theorem pekarTranslationSeparationConstant_bound (y : Spatial.EuclideanSpace3) :
    pekarTranslationSeparationConstant * min (‖y‖ ^ 2) 1 ≤ pekarTranslationDefect y :=
  pekarTranslationDefect_global_lower.choose_spec.2 y

/-- A common Gaussian decay rate, uniform in the finite squeezed modes. -/
def pekarSqueezedGaussianDecay (β : ℝ) : ℝ :=
  min ((Real.sqrt (Real.sqrt β)) ^ 2 * pekarTranslationSeparationConstant / 2)
    pekarGaussianCoefficient

theorem pekarSqueezedGaussianDecay_pos {β : ℝ} (hβ : 0 < β) :
    0 < pekarSqueezedGaussianDecay β := by
  unfold pekarSqueezedGaussianDecay
  exact lt_min (div_pos (mul_pos (sq_pos_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hβ)))
    pekarTranslationSeparationConstant_pos) (by norm_num)) pekarGaussianCoefficient_pos

theorem pekarSqueezedGaussianDecay_le (β : ℝ) :
    pekarSqueezedGaussianDecay β ≤ pekarGaussianCoefficient := min_le_right _ _

variable {K : Type*} {M : ℕ}

theorem finiteSqueezedPekarTranslationExponent_decay_lower
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    pekarSqueezedGaussianDecay β * min (‖y‖ ^ 2) 1 ≤
      finiteSqueezedPekarTranslationExponent b d α P y := by
  let r := Real.sqrt (Real.sqrt β)
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hβ)
  have hd (i : Fin M) : d i < 1 := by linarith only [hgap i, hβ]
  have h := finiteSqueezingPositionTransform_lower_bound b d hd hβ hβ1 hgap
    (pekarRealTranslationDifference y)
  have hs := mul_self_le_mul_self (mul_nonneg hr.le (norm_nonneg _)) h
  have hnorm := pekarRealTranslationDifference_norm_sq y
  have hl := mul_le_mul_of_nonneg_left (pekarTranslationSeparationConstant_bound y) (sq_nonneg r)
  have hc := mul_le_mul_of_nonneg_right
    (min_le_left (r ^ 2 * pekarTranslationSeparationConstant / 2) pekarGaussianCoefficient)
    (le_min (sq_nonneg ‖y‖) zero_le_one)
  change pekarSqueezedGaussianDecay β * min (‖y‖ ^ 2) 1 ≤
    r ^ 2 * pekarTranslationSeparationConstant / 2 * min (‖y‖ ^ 2) 1 at hc
  rw [finiteSqueezedPekarTranslationExponent, finiteSqueezedPekarRelativeField_norm_sq]
  nlinarith only [hs, hnorm, hl, hc,
    sq_nonneg ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- G1 for the actual squeezed field, including Bochner integrability,
the precise three-dimensional Gaussian moment, and the exterior tail. -/
theorem finiteSqueezedPekarGaussian_integral_bound
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    {β s G : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i)
    (hs : 0 < s) (hG : 0 ≤ G) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (f : Spatial.EuclideanSpace3 → E) (hf : AEStronglyMeasurable f)
    (g : Spatial.EuclideanSpace3 → ℝ) (m : ℕ)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ G)
    (hint : Integrable (fun y : Spatial.EuclideanSpace3 => ‖y‖ ^ m * g y))
    (hbound : ∀ᵐ y, ‖f y‖ ≤ ‖y‖ ^ m * g y *
      Real.exp (-(s ^ 2 * finiteSqueezedPekarTranslationExponent b d α P y))) :
    Integrable f ∧ ‖∫ y, f y‖ ≤
      G * (s ^ (3 + m))⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) m (pekarSqueezedGaussianDecay β) +
      Real.exp (-pekarSqueezedGaussianDecay β * s ^ 2) * ∫ y, ‖y‖ ^ m * g y := by
  simpa only [physical_finrank] using gaussian_localized_integrable_and_integral_bound
    f hf (finiteSqueezedPekarTranslationExponent b d α P) g m
    (pekarSqueezedGaussianDecay_pos hβ) hs hG
    (finiteSqueezedPekarTranslationExponent_decay_lower b d hβ hβ1 hgap α P)
    hg hint hbound

/-- G2 for the actual squeezed field. The small quadratic contribution is
explicitly `O(α⁻²)` and the quartic contribution gains two Gaussian powers.
No spectral threshold theorem enters this estimate. -/
theorem finiteSqueezedPekarGaussian_comparison_integral_bound
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (horth : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarFieldOrdinaryWordL2 [j]⟫_ℝ = 0)
    {β α s G : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i)
    (hα : 0 < α) (hs : 0 < s) (hG : 0 ≤ G) (P : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (f : Spatial.EuclideanSpace3 → E) (hf : AEStronglyMeasurable f)
    (g : Spatial.EuclideanSpace3 → ℝ) (m : ℕ)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ G)
    (hint : Integrable (fun y : Spatial.EuclideanSpace3 => ‖y‖ ^ m * g y))
    (hbound : ∀ᵐ y, ‖f y‖ ≤ ‖y‖ ^ m * g y *
      |Real.exp (-(s ^ 2 * finiteSqueezedPekarTranslationExponent b d α P y)) -
        Real.exp (-pekarGaussianCoefficient * s ^ 2 * ‖y‖ ^ 2)|) :
    Integrable f ∧ ‖∫ y, f y‖ ≤
      (G * s ^ 2 * (pekarSqueezedMomentumNormConstant β ^ 2 / (2 * α ^ 2))) *
        (s ^ (3 + (m + 2)))⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) (m + 2) (pekarSqueezedGaussianDecay β) +
      (G * s ^ 2 * pekarSqueezedQuarticConstant) *
        (s ^ (3 + (m + 4)))⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) (m + 4) (pekarSqueezedGaussianDecay β) +
      (2 * Real.exp (-pekarSqueezedGaussianDecay β * s ^ 2)) * ∫ y, ‖y‖ ^ m * g y := by
  have hD₂ : 0 ≤ pekarSqueezedMomentumNormConstant β ^ 2 / (2 * α ^ 2) := by positivity
  simpa only [physical_finrank] using gaussian_comparison_integrable_and_integral_bound
    f hf (finiteSqueezedPekarTranslationExponent b d α P) g m
    (pekarSqueezedGaussianDecay_pos hβ) hs (pekarSqueezedGaussianDecay_le β) hG hD₂
    pekarSqueezedQuarticConstant_nonneg
    (finiteSqueezedPekarTranslationExponent_decay_lower b d hβ hβ1 hgap α P)
    (fun y _ => finiteSqueezedPekarTranslationExponent_remainder b d hd horth hβ hβ1 hgap hα P y hP)
    hg hint hbound

end Spatial
