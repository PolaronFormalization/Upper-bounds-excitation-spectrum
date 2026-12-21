import ExcitationUpperBound.Pekar.FirstVariation

/-! The actual electron quartic expansion and its second-variation coefficient.
This is the analytic functional calculation, not a reduced-inverse or kernel assertion. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

private lemma real_affine_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (t : ℝ) :
    ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private lemma real_quadratic_curve_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y z : E) (t : ℝ) :
    ‖x + (2 * t) • y + (t ^ 2) • z‖ ^ 2 =
      ‖x‖ ^ 2 + 4 * t * ⟪x, y⟫_ℝ +
        t ^ 2 * (2 * ⟪x, z⟫_ℝ + 4 * ‖y‖ ^ 2) +
        4 * t ^ 3 * ⟪y, z⟫_ℝ + t ^ 4 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The actual first-variation coefficient, expressed with the real Hilbert
pairings of the original gradient and Riesz fields. -/
def pekarElectronVariationLinear (u h : SobolevWeakSpace 1) : ℝ :=
  2 * ⟪sobolevGradientCLM u, sobolevGradientCLM h⟫_ℝ -
    4 * ⟪pekarDensityField u, sobolevCrossDensityField u h⟫_ℝ

/-- The actual quadratic coefficient before mass-constraint correction. -/
def pekarElectronVariationQuadratic (u h : SobolevWeakSpace 1) : ℝ :=
  sobolevGradientNorm h ^ 2 - 2 * ⟪pekarDensityField u, pekarDensityField h⟫_ℝ -
    4 * ‖sobolevCrossDensityField u h‖ ^ 2

/-- Exact finite quartic expansion on the original complex H¹ carrier. -/
theorem pekarElectronEnergy_real_quartic (u h : SobolevWeakSpace 1) (t : ℝ) :
    pekarElectronEnergy (u + t • h) = pekarElectronEnergy u +
      t * pekarElectronVariationLinear u h + t ^ 2 * pekarElectronVariationQuadratic u h -
      4 * t ^ 3 * ⟪sobolevCrossDensityField u h, pekarDensityField h⟫_ℝ -
      t ^ 4 * ‖pekarDensityField h‖ ^ 2 := by
  have hg : sobolevGradientCLM (u + t • h) =
      sobolevGradientCLM u + t • sobolevGradientCLM h := by
    rw [map_add]
    exact congrArg (fun z => sobolevGradientCLM u + z)
      ((sobolevGradientCLM.restrictScalars ℝ).map_smul t h)
  unfold pekarElectronEnergy pekarElectronVariationLinear pekarElectronVariationQuadratic
  simp_rw [← sobolevGradientCLM_norm]
  rw [hg, pekarDensityField_real_variation, real_affine_norm_sq,
    real_quadratic_curve_norm_sq]
  ring

/-- The second-variation quotient is its genuine quadratic coefficient;
no differentiability or Hessian identity is taken as an assumption. -/
theorem pekarElectronEnergy_second_variation (u h : SobolevWeakSpace 1) :
    Tendsto (fun t : ℝ => (pekarElectronEnergy (u + t • h) - pekarElectronEnergy u -
        t * pekarElectronVariationLinear u h) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (𝓝 (pekarElectronVariationQuadratic u h)) := by
  let Q := pekarElectronVariationQuadratic u h
  let R := ⟪sobolevCrossDensityField u h, pekarDensityField h⟫_ℝ
  let D := ‖pekarDensityField h‖ ^ 2
  have hc : Continuous (fun t : ℝ => Q - 4 * t * R - t ^ 2 * D) := by fun_prop
  have ht : Tendsto (fun t : ℝ => Q - 4 * t * R - t ^ 2 * D) (𝓝 0) (𝓝 Q) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
      hc.tendsto (0 : ℝ)
  apply (ht.mono_left inf_le_left).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have htne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
  rw [pekarElectronEnergy_real_quartic]
  dsimp [Q, R, D]
  field_simp [htne]
  <;> ring

end Spatial.Analysis
