import ExcitationUpperBound.Pekar.SecondVariation
import ExcitationUpperBound.Pekar.Virial

/-! The normalized tangent curve and actual constrained electron quadratic
coefficient, derived without reduced inverses or spectral assumptions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

def pekarNormalizedTangent (u h : SobolevWeakSpace 1) (t : ℝ) : SobolevWeakSpace 1 :=
  (Real.sqrt (1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2))⁻¹ • (u + t • h)

lemma pekarNormalizedTangent_den_pos (h : SobolevWeakSpace 1) (t : ℝ) :
    0 < 1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2 := by positivity

/-- The actual source normalization, using real tangent orthogonality. -/
theorem pekarNormalizedTangent_mass (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0)
    (t : ℝ) : ‖(pekarNormalizedTangent u h t).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
  let A := 1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2
  have hA : 0 < A := pekarNormalizedTangent_den_pos h t
  have hlin : ‖u.val (SobolevMultiIndex.zero 1) + t • h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = A := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, hmass, horth]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero]
    dsimp [A]
    ring
  have hc : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  change ‖(Real.sqrt A)⁻¹ •
    (u.val (SobolevMultiIndex.zero 1) + t • h.val (SobolevMultiIndex.zero 1))‖ ^ 2 = 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc, hlin, inv_mul_cancel₀ hA.ne']

/-- Exact rational energy identity, before using any minimizer properties. -/
lemma pekarNormalizedTangent_energy (u h : SobolevWeakSpace 1) (t : ℝ) :
    pekarElectronEnergy (pekarNormalizedTangent u h t) =
      (pekarElectronEnergy (u + t • h) +
        ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2 * sobolevGradientNorm (u + t • h) ^ 2) /
      (1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2) ^ 2 := by
  let A := 1 + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * t ^ 2
  have hA : 0 < A := pekarNormalizedTangent_den_pos h t
  have hc : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  have hc4 : ((Real.sqrt A)⁻¹) ^ 4 = (A ^ 2)⁻¹ := by
    calc
      _ = (((Real.sqrt A)⁻¹) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hc, inv_pow]
  unfold pekarNormalizedTangent
  rw [pekarElectronEnergy_real_smul]
  change ((Real.sqrt A)⁻¹) ^ 2 * sobolevGradientNorm (u + t • h) ^ 2 -
      ((Real.sqrt A)⁻¹) ^ 4 * ‖pekarDensityField (u + t • h)‖ ^ 2 = _
  rw [hc, hc4]
  unfold pekarElectronEnergy
  dsimp [A]
  field_simp [(pekarNormalizedTangent_den_pos h t).ne']
  <;> ring

/-- The mass correction to the genuine second variation, prior to imposing
stationarity or the virial identity. -/
theorem pekarNormalizedTangent_second_remainder (u h : SobolevWeakSpace 1) :
    Tendsto (fun t : ℝ => (pekarElectronEnergy (pekarNormalizedTangent u h t) -
        pekarElectronEnergy u - t * pekarElectronVariationLinear u h) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (pekarElectronVariationQuadratic u h + ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 *
        sobolevGradientNorm u ^ 2 - 2 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 * pekarElectronEnergy u)) := by
  let s := ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2
  let l : Filter ℝ := nhdsWithin 0 ({0} : Set ℝ)ᶜ
  let q := fun t : ℝ => (pekarElectronEnergy (u + t • h) - pekarElectronEnergy u -
    t * pekarElectronVariationLinear u h) / t ^ 2
  let k := fun t : ℝ => s * sobolevGradientNorm (u + t • h) ^ 2 -
    (2 * s + s ^ 2 * t ^ 2) * pekarElectronEnergy u -
    (2 * s * t + s ^ 2 * t ^ 3) * pekarElectronVariationLinear u h
  have hTc : Continuous (fun t : ℝ => sobolevGradientNorm (u + t • h) ^ 2) :=
    (continuous_sobolevGradientNorm.comp (continuous_const.add (continuous_id.smul continuous_const))).pow 2
  have hkc : Continuous k := by dsimp [k]; fun_prop
  have hkt : Tendsto k l (𝓝 (s * sobolevGradientNorm u ^ 2 - 2 * s * pekarElectronEnergy u)) := by
    simpa only [l, nhdsWithin, k, mul_zero, zero_mul, add_zero, sub_zero, zero_smul,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      (hkc.tendsto (0 : ℝ)).mono_left inf_le_left
  have hdc : Continuous (fun t : ℝ => (1 + s * t ^ 2) ^ 2) := by fun_prop
  have hdt : Tendsto (fun t : ℝ => (1 + s * t ^ 2) ^ 2) l (𝓝 1) := by
    simpa only [l, nhdsWithin, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, one_pow] using
      (hdc.tendsto (0 : ℝ)).mono_left inf_le_left
  have hq : Tendsto q l (𝓝 (pekarElectronVariationQuadratic u h)) :=
    pekarElectronEnergy_second_variation u h
  have ht := (hq.add hkt).div hdt (by norm_num : (1 : ℝ) ≠ 0)
  have ht' : Tendsto (fun t : ℝ => (q t + k t) / (1 + s * t ^ 2) ^ 2) l
      (𝓝 (pekarElectronVariationQuadratic u h + s * sobolevGradientNorm u ^ 2 -
        2 * s * pekarElectronEnergy u)) := by simpa only [Pi.div_def, Pi.add_def, div_one, add_sub_assoc] using ht
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have htne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
  rw [pekarNormalizedTangent_energy]
  dsimp [q, k, s]
  field_simp [htne, (pekarNormalizedTangent_den_pos h t).ne']
  <;> ring

private lemma real_complex_inner_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- At a minimizer the tangent linear coefficient vanishes. -/
lemma pekar_minimizer_tangent_linear_zero (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0) :
    pekarElectronVariationLinear u h = 0 := by
  have hs := pekar_minimizer_real_stationarity u hmass henergy h
  have horth' : (⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re = 0 := by
    rw [← real_complex_inner_bridge]
    exact horth
  rw [horth', mul_zero] at hs
  unfold pekarElectronVariationLinear
  rw [real_complex_inner_bridge, real_complex_inner_bridge]
  change 2 * (⟪sobolevGradientCLM u, sobolevGradientCLM h⟫_ℂ).re -
    4 * (⟪pekarDensityField u, sobolevCrossDensityField u h⟫_ℂ).re = 0
  linarith

/-- The exact constrained electron quadratic form, including the source
multiplier 3 e(1), is obtained by normalized actual variations. -/
theorem pekar_minimizer_normalized_second_variation (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0) :
    Tendsto (fun t : ℝ => (pekarElectronEnergy (pekarNormalizedTangent u h t) - pekarMassEnergy 1) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (pekarElectronVariationQuadratic u h -
        3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2)) := by
  have ht := pekarNormalizedTangent_second_remainder u h
  rw [pekar_minimizer_tangent_linear_zero u h hmass henergy horth] at ht
  simp only [mul_zero, sub_zero] at ht
  rw [henergy, pekar_minimizer_kinetic_energy u hmass henergy] at ht
  convert ht using 1 <;> ring

/-- Positivity follows from actual global constrained minimality. -/
theorem pekar_minimizer_constrained_quadratic_nonneg (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0) :
    0 ≤ pekarElectronVariationQuadratic u h -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  apply ge_of_tendsto (pekar_minimizer_normalized_second_variation u h hmass henergy horth)
  exact Eventually.of_forall (fun t => div_nonneg
    (sub_nonneg.mpr (pekarMassEnergy_le (pekarNormalizedTangent_mass u h hmass horth t))) (sq_nonneg t))

end Spatial.Analysis
