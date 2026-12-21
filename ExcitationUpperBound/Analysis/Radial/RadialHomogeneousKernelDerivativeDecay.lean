import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDecay
import ExcitationUpperBound.Pekar.Decay.ExponentialMoments

/-! The unit-Choquard rescaling inherits actual exponential bounds and
polynomial L² moments for its coordinate derivatives. These are the
concrete domain inputs for the dilation response, not a new carrier. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

private lemma smooth_word (f : Spatial.EuclideanSpace3 → ℂ) (hf : ContDiff ℝ ∞ f)
    (w : List (Fin 3)) : ContDiff ℝ ∞ (coordinateWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    exact ((contDiff_infty_iff_fderiv.mp ih).2).clm_apply contDiff_const

private lemma scaled_direction (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (r : ℝ) (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => c * f (r • y)) x v =
      c * (r : ℂ) * fderiv ℝ f (r • x) v := by
  let L : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
    r • ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3
  have hd := ((((hf.differentiable (by simp)) (r • x)).hasFDerivAt).comp x
    L.hasFDerivAt).const_smul c
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T v) hd.fderiv
  change fderiv ℝ (fun y => c * f (r • y)) x v =
    c • (fderiv ℝ f (r • x) (r • v)) at he
  rw [map_smul] at he
  simpa only [Complex.real_smul, smul_eq_mul, mul_assoc] using he

lemma pekarUnitChoquard_word_scaling (w : List (Fin 3)) :
    coordinateWordDerivative w pekarUnitChoquardRepresentative =
      fun x => ((pekarUnitChoquardAmplitude : ℂ) *
        ((pekarUnitChoquardScale⁻¹ : ℝ) : ℂ) ^ w.length) *
        coordinateWordDerivative w pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x) := by
  induction w with
  | nil =>
    funext x
    simp only [coordinateWordDerivative, ContDiff.directionWordDerivative, List.map_nil,
      List.length_nil, pow_zero, mul_one, pekarUnitChoquardRepresentative]
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w pekarUnitChoquardRepresentative) x (momentumAxis j)) = _
    rw [ih]
    funext x
    change fderiv ℝ (fun y => ((pekarUnitChoquardAmplitude : ℂ) *
        ((pekarUnitChoquardScale⁻¹ : ℝ) : ℂ) ^ w.length) *
        coordinateWordDerivative w pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • y)) x (momentumAxis j) =
      ((pekarUnitChoquardAmplitude : ℂ) * ((pekarUnitChoquardScale⁻¹ : ℝ) : ℂ) ^ (w.length + 1)) *
        fderiv ℝ (coordinateWordDerivative w pekarCenteredRepresentative)
          (pekarUnitChoquardScale⁻¹ • x) (momentumAxis j)
    rw [scaled_direction _ (smooth_word _ pekarCenteredRepresentative_contDiff w), pow_succ]
    ring

/-- A single positive rate works for every finite coordinate word. -/
theorem exists_pekarUnitChoquard_word_exp_bounds :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Spatial.EuclideanSpace3,
        ‖coordinateWordDerivative w pekarUnitChoquardRepresentative x‖ ≤ C * Real.exp (-a * ‖x‖) := by
  let s := pekarUnitChoquardScale
  let b := s / 2
  have hs : 0 < s := pekarUnitChoquardScale_pos
  have hb : 0 < b := half_pos hs
  have hbμ : b < Real.sqrt (-3 * pekarMassEnergy 1) := half_lt_self hs
  refine ⟨b * s⁻¹, mul_pos hb (inv_pos.mpr hs), ?_⟩
  intro w
  obtain ⟨C, hC, hbound⟩ := (pekarCenteredRepresentative_exponential_decay hb hbμ).1 w
  let c : ℂ := (pekarUnitChoquardAmplitude : ℂ) * ((s⁻¹ : ℝ) : ℂ) ^ w.length
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro x
  rw [pekarUnitChoquard_word_scaling]
  change ‖c * coordinateWordDerivative w pekarCenteredRepresentative (s⁻¹ • x)‖ ≤ _
  rw [norm_mul]
  have hn : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have h := mul_le_mul_of_nonneg_left (hbound (s⁻¹ • x)) (norm_nonneg c)
  rw [hn] at h
  calc
    _ ≤ ‖c‖ * (C * Real.exp (-b * (s⁻¹ * ‖x‖))) := h
    _ = _ := by
      rw [show -b * (s⁻¹ * ‖x‖) = -(b * s⁻¹) * ‖x‖ by ring]
      ring

lemma pekarUnitChoquard_word_contDiff (w : List (Fin 3)) :
    ContDiff ℝ ∞ (coordinateWordDerivative w pekarUnitChoquardRepresentative) :=
  smooth_word _ pekarUnitChoquardRepresentative_contDiff w

/-- All polynomial square moments needed for R and its first derivatives
are finite on the original E3 volume. -/
theorem integrable_pekarUnitChoquard_word_polynomial_moment (w : List (Fin 3)) (n : ℕ) :
    Integrable (fun x : Spatial.EuclideanSpace3 => ‖x‖ ^ n *
      ‖coordinateWordDerivative w pekarUnitChoquardRepresentative x‖ ^ 2) volume := by
  obtain ⟨a, ha, hb⟩ := exists_pekarUnitChoquard_word_exp_bounds
  obtain ⟨C, hC, hc⟩ := hb w
  exact integrable_spatial_norm_pow_sq_of_exp_bound _
    (pekarUnitChoquard_word_contDiff w).continuous n ha hC hc

end Spatial.Analysis
