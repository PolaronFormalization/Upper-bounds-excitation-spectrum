import ExcitationUpperBound.Analysis.Potential.YukawaRegularization
import ExcitationUpperBound.Analysis.Potential.YukawaCutoffError
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! The ordinary L¹ distributional first derivative of the actual Yukawa kernel.
The small-ball error is proved separately and tends to zero; no L² gradient graph
is used for the singular kernel. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

/-- Actual directional derivatives are integrable, although they need not be square integrable. -/
theorem integrable_yukawaKernel_directional {μ : ℝ} (hμ : 0 < μ)
    (v : Spatial.EuclideanSpace3) :
    Integrable (fun x => fderiv ℝ (yukawaKernel μ) x v) volume := by
  apply ((integrable_yukawaGradientRadialDensity hμ).mul_const ‖v‖).mono'
    (measurable_fderiv_apply_const ℝ (yukawaKernel μ) v).aestronglyMeasurable
  have hn : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with x hx
  simpa only [norm_fderiv_yukawaKernel hμ hx] using
    (fderiv ℝ (yukawaKernel μ) x).le_opNorm v

private def yukawaWeakScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma yukawaWeakScale_pos (n : ℕ) : 0 < yukawaWeakScale n := by
  unfold yukawaWeakScale
  positivity

private lemma measurable_yukawaExcision (ε : ℝ) :
    Measurable (fun x : Spatial.EuclideanSpace3 => (1 : ℝ) - spatialCutoff ε x) := by
  simpa only [Pi.sub_def] using
    (measurable_const (a := (1 : ℝ))).sub (spatialCutoff_contDiff ε).continuous.measurable

private lemma norm_yukawaExcision_le_one (ε : ℝ) (x : Spatial.EuclideanSpace3) :
    ‖1 - spatialCutoff ε x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (yukawaExcision_nonneg ε x)]
  exact yukawaExcision_le_one ε x

private lemma tendsto_yukawaExcision {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => 1 - spatialCutoff (yukawaWeakScale n) x) atTop (𝓝 (1 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 2 * yukawaWeakScale n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [yukawaWeakScale, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn
  rw [spatialCutoff_eq_zero (yukawaWeakScale_pos n) hn.le, sub_zero]

private lemma integrable_yukawaExcision_smul {F : Spatial.EuclideanSpace3 → ℂ}
    (hF : Integrable F volume) (ε : ℝ) :
    Integrable (fun x => (1 - spatialCutoff ε x) • F x) volume := by
  simpa only [Pi.smul_def'] using hF.bdd_smul 1
    (measurable_yukawaExcision ε).aestronglyMeasurable
    (Eventually.of_forall (norm_yukawaExcision_le_one ε))

/-- Inner excision converges under every genuine L¹ complex test integral. -/
lemma tendsto_integral_yukawaExcision {F : Spatial.EuclideanSpace3 → ℂ}
    (hF : Integrable F volume) :
    Tendsto (fun n : ℕ => ∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • F x)
      atTop (𝓝 (∫ x, F x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
  · intro n
    exact (integrable_yukawaExcision_smul hF _).aestronglyMeasurable
  · exact hF.norm
  · intro n
    exact Eventually.of_forall (fun x => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (norm_yukawaExcision_le_one _ x) (norm_nonneg _)).trans_eq
        (one_mul _))
  · have hn : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    simpa only [one_smul] using (tendsto_yukawaExcision hx).smul
      (tendsto_const_nhds (x := F x))

/-- The ordinary weak derivative identity, with its actual compact test and actual
Fréchet derivative representative. Both sides are integrable L¹ products. -/
theorem yukawaKernel_integration_by_parts {μ : ℝ} (hμ : 0 < μ)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    (∫ x, yukawaKernel μ x • (CompactSchwartzTest.coordinateDerivative j φ).val x) =
      -∫ x, (fderiv ℝ (yukawaKernel μ) x (momentumAxis j)) • φ.val x := by
  let ψ := CompactSchwartzTest.coordinateDerivative j φ
  let F : Spatial.EuclideanSpace3 → ℂ := fun x => yukawaKernel μ x • ψ.val x
  let G : Spatial.EuclideanSpace3 → ℂ := fun x =>
    (fderiv ℝ (yukawaKernel μ) x (momentumAxis j)) • φ.val x
  obtain ⟨B, hB⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  obtain ⟨D, hD⟩ := ψ.property.exists_bound_of_continuous ψ.val.continuous
  have hF : Integrable F (volume : Measure Spatial.EuclideanSpace3) := by
    simpa only [F, Pi.smul_def'] using (yukawaKernel_integrable hμ).smul_bdd D
      ψ.val.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have hG : Integrable G (volume : Measure Spatial.EuclideanSpace3) := by
    simpa only [G, Pi.smul_def'] using
      (integrable_yukawaKernel_directional hμ (momentumAxis j)).smul_bdd B
        φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  obtain ⟨C, hC, herror⟩ := exists_yukawaCutoffError_bound φ
  have hE : Tendsto (fun n : ℕ => ∫ x, yukawaCutoffError μ (yukawaWeakScale n) j φ x)
      atTop (𝓝 (0 : ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => (herror μ hμ _ (yukawaWeakScale_pos n) j).2)
    simpa only [yukawaWeakScale, mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hidentity (n : ℕ) :
      (∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • F x) =
        -((∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • G x) -
          ∫ x, yukawaCutoffError μ (yukawaWeakScale n) j φ x) := by
    let ε := yukawaWeakScale n
    have hε : 0 < ε := yukawaWeakScale_pos n
    have hi := yukawaRegularization_integration_by_parts hμ hε j φ
    have hleft : (fun x => yukawaRegularization μ ε x • ψ.val x) =
        (fun x => (1 - spatialCutoff ε x) • F x) := by
      funext x
      change (yukawaKernel μ x * (1 - spatialCutoff ε x)) • ψ.val x = _
      rw [mul_comm, mul_smul]
    have hright : (fun x => fderiv ℝ (yukawaRegularization μ ε) x (momentumAxis j) • φ.val x) =
        (fun x => (1 - spatialCutoff ε x) • G x - yukawaCutoffError μ ε j φ x) := by
      funext x
      rw [fderiv_yukawaRegularization hμ hε]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      simp only [G, yukawaCutoffError, Complex.real_smul]
      push_cast
      ring
    change (∫ x, yukawaRegularization μ ε x • ψ.val x) = _ at hi
    rw [hleft, hright, integral_sub (integrable_yukawaExcision_smul hG ε)
      (herror μ hμ ε hε j).1] at hi
    exact hi
  have hA := tendsto_integral_yukawaExcision hF
  have hR := ((tendsto_integral_yukawaExcision hG).sub hE).neg
  have heq : (fun n : ℕ => ∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • F x) =
      (fun n => -((∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • G x) -
        ∫ x, yukawaCutoffError μ (yukawaWeakScale n) j φ x)) := funext hidentity
  rw [heq] at hA
  have he := tendsto_nhds_unique hA hR
  simpa only [F, G, ψ, sub_zero] using he

end Spatial.Analysis
