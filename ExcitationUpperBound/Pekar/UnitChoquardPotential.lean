import ExcitationUpperBound.Pekar.UnitChoquardProfile
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure

/-! Exact Coulomb normalization of the unit-multiplier Choquard profile.
The ordinary convolution is the existing Coulomb integral. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The source V=C(Q²), without the physical coefficient c=1/(2π). -/
def pekarUnitChoquardPotential (x : Spatial.EuclideanSpace3) : ℂ :=
  coulombPotential (fun y => (‖pekarUnitChoquardRepresentative y‖ ^ 2 : ℂ)) x

private lemma real_integral_rescale (a : ℝ) (ha : 0 < a)
    (F : Spatial.EuclideanSpace3 → ℝ) :
    (∫ x, F x) = a ^ 3 * ∫ x, F (a • x) := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure Spatial.EuclideanSpace3) F a (hR := ha.le)
  rw [physical_finrank] at h
  change (∫ x, F (a • x)) = (a ^ 3)⁻¹ * ∫ x, F x at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]

private lemma real_coulomb_rescale (a : ℝ) (ha : 0 < a) (b : ℝ)
    (ρ : Spatial.EuclideanSpace3 → ℝ) (x : Spatial.EuclideanSpace3) :
    (∫ y, ‖x - y‖⁻¹ * (b ^ 2 * ρ (a⁻¹ • y))) =
      (b ^ 2 * a ^ 2) * ∫ y, ‖a⁻¹ • x - y‖⁻¹ * ρ y := by
  rw [real_integral_rescale a ha]
  have he : (fun y : Spatial.EuclideanSpace3 =>
      ‖x - a • y‖⁻¹ * (b ^ 2 * ρ (a⁻¹ • (a • y)))) =
      (fun y => (a⁻¹ * b ^ 2) * (‖a⁻¹ • x - y‖⁻¹ * ρ y)) := by
    funext y
    have hx : x - a • y = a • (a⁻¹ • x - y) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hx, norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev,
      smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    ring
  rw [he, integral_const_mul]
  have hcoef : a ^ 3 * (a⁻¹ * b ^ 2) = b ^ 2 * a ^ 2 := by
    field_simp [ha.ne']
    <;> ring
  rw [← mul_assoc, hcoef]

lemma pekarUnitChoquard_amplitude_scale_identity :
    pekarUnitChoquardAmplitude ^ 2 * pekarUnitChoquardScale ^ 2 =
      (1 / (2 * Real.pi)) / (-3 * pekarMassEnergy 1) := by
  have hμ : 0 < -3 * pekarMassEnergy 1 := by linarith [pekarMassEnergy_one_neg]
  have hc : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  unfold pekarUnitChoquardAmplitude pekarUnitChoquardScale
  rw [div_pow, Real.sq_sqrt hc, Real.sq_sqrt hμ.le]
  field_simp [hμ.ne']
  <;> ring

private lemma centered_coulomb_representative (x : Spatial.EuclideanSpace3) :
    pekarCoulombPotential pekarCenteredMinimizer x =
      (1 / (2 * Real.pi) : ℂ) *
        coulombPotential (fun y => (‖pekarCenteredRepresentative y‖ ^ 2 : ℂ)) x := by
  unfold pekarCoulombPotential
  congr 1
  apply integral_congr_ae
  filter_upwards [pekarCenteredRepresentative_ae] with y hy
  change (‖x - y‖⁻¹ : ℂ) * (sobolevCoulombDensity pekarCenteredMinimizer y : ℂ) = _
  unfold sobolevCoulombDensity
  rw [hy]
  simp only [Complex.ofReal_pow]

/-- The exact V(x)=μ⁻¹ U(x/√μ) relation. -/
theorem pekarUnitChoquardPotential_eq (x : Spatial.EuclideanSpace3) :
    pekarUnitChoquardPotential x =
      ((-3 * pekarMassEnergy 1)⁻¹ : ℂ) *
        pekarCoulombPotential pekarCenteredMinimizer (pekarUnitChoquardScale⁻¹ • x) := by
  let a := pekarUnitChoquardScale
  let b := pekarUnitChoquardAmplitude
  have hb : 0 < b := pekarUnitChoquardAmplitude_pos
  have hρcenter : (fun y : Spatial.EuclideanSpace3 => (‖pekarCenteredRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((‖pekarCenteredRepresentative y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    norm_cast
  have hcenter : pekarCoulombPotential pekarCenteredMinimizer (a⁻¹ • x) =
      (1 / (2 * Real.pi) : ℂ) *
        ((∫ y, ‖a⁻¹ • x - y‖⁻¹ * ‖pekarCenteredRepresentative y‖ ^ 2 : ℝ) : ℂ) := by
    rw [centered_coulomb_representative]
    congr 1
    rw [hρcenter]
    exact coulombPotential_ofReal (ρ := fun y => ‖pekarCenteredRepresentative y‖ ^ 2) _
  have hden : (fun y : Spatial.EuclideanSpace3 => ‖pekarUnitChoquardRepresentative y‖ ^ 2) =
      (fun y => b ^ 2 * ‖pekarCenteredRepresentative (a⁻¹ • y)‖ ^ 2) := by
    funext y
    change ‖(b : ℂ) * pekarCenteredRepresentative (a⁻¹ • y)‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hρQ : (fun y : Spatial.EuclideanSpace3 => (‖pekarUnitChoquardRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((‖pekarUnitChoquardRepresentative y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    norm_cast
  unfold pekarUnitChoquardPotential
  rw [hρQ]
  rw [coulombPotential_ofReal (ρ := fun y => ‖pekarUnitChoquardRepresentative y‖ ^ 2)]
  simp_rw [congrFun hden]
  rw [real_coulomb_rescale a pekarUnitChoquardScale_pos b
    (fun y => ‖pekarCenteredRepresentative y‖ ^ 2) x, Complex.ofReal_mul]
  have hc : b ^ 2 * a ^ 2 =
      (-3 * pekarMassEnergy 1)⁻¹ * (1 / (2 * Real.pi)) := by
    rw [pekarUnitChoquard_amplitude_scale_identity, div_eq_mul_inv, mul_comm]
  have hcoef : ((b ^ 2 * a ^ 2 : ℝ) : ℂ) =
      ((-3 * pekarMassEnergy 1)⁻¹ : ℂ) * (1 / (2 * Real.pi) : ℂ) := by
    rw [hc]
    push_cast
    <;> ring
  rw [hcoef, hcenter]
  ring

end Spatial.Analysis
