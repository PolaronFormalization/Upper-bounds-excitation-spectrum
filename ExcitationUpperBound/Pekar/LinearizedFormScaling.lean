import ExcitationUpperBound.Pekar.LinearizedDilation
import ExcitationUpperBound.Pekar.Electron.ElectronSesquilinear
import ExcitationUpperBound.Pekar.QuarticQuadraticBound
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombComposition

/-! Physical linearized form and the Coulomb scaling used in its domain
bridge. The physical diagonal is the already verified quartic coefficient. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The physical real L₊ form on the original H¹ graph: electron form minus
S* S, with S h = 2 I₁(ψ h). -/
def pekarPhysicalLinearizedRealForm (h k : SobolevRealWeakSpace 1) : ℝ :=
  (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy (SobolevRealWeakSpace.toComplex h)
      (SobolevRealWeakSpace.toComplex k)).re -
  4 * (⟪sobolevCrossDensityField pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h),
    sobolevCrossDensityField pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k)⟫_ℂ).re

/-- No independent quadratic form is postulated by the physical definition. -/
theorem pekarPhysicalLinearizedRealForm_self (h : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm h h = pekarQuarticQ (SobolevRealWeakSpace.toComplex h) := by
  let f := sobolevCrossDensityField pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h)
  have hh := norm_sq_eq_re_inner (𝕜 := ℂ) f
  change ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re at hh
  unfold pekarPhysicalLinearizedRealForm pekarQuarticQ
  rw [pekarElectronSesq_re_self, pekarQuarticLinearField_norm]
  change pekarElectronForm pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h) -
    4 * (⟪f, f⟫_ℂ).re =
    pekarElectronForm pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h) - (2 * ‖f‖) ^ 2
  rw [← hh]
  ring

/-- Exact mixed Coulomb coefficient of the nonlocal physical Hessian. -/
theorem pekarPhysicalLinearizedRealForm_coulomb (h k : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm h k =
      (pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy (SobolevRealWeakSpace.toComplex h)
          (SobolevRealWeakSpace.toComplex k)).re -
      (1 / Real.pi) * realCoulombPairing
        (sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
        (sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k)) := by
  have hc := inner_rieszRealDensityValue
    (sobolevCrossDensity_memLp_one pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
    (sobolevCrossDensity_memLp_three pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
    (sobolevCrossDensity_memLp_one pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k))
    (sobolevCrossDensity_memLp_three pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k))
  unfold pekarPhysicalLinearizedRealForm sobolevCrossDensityField
  rw [hc, Complex.ofReal_re]
  congr 1
  field_simp

/-- The exact a⁵ Jacobian/kernel balance for the mixed Coulomb term.
This is the two-density version of the blueprint's a² potential scaling. -/
theorem realCoulombPairing_rescale (a : ℝ) (ha : 0 < a) (b : ℝ)
    (ρ σ : Spatial.EuclideanSpace3 → ℝ) :
    realCoulombPairing (fun x => b ^ 2 * ρ (a⁻¹ • x))
      (fun x => b ^ 2 * σ (a⁻¹ • x)) =
      (b ^ 4 * a ^ 5) * realCoulombPairing ρ σ := by
  have hs (F : Spatial.EuclideanSpace3 → ℝ) :
      (∫ x, F x) = a ^ 3 * ∫ x, F (a • x) := by
    have h := Measure.integral_comp_smul_of_nonneg
      (volume : Measure Spatial.EuclideanSpace3) F a (hR := ha.le)
    rw [physical_finrank] at h
    change (∫ x, F (a • x)) = (a ^ 3)⁻¹ * ∫ x, F x at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]
  have hi (x : Spatial.EuclideanSpace3) :
      (∫ y, ‖a • x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y))) =
        (b ^ 2 * a ^ 2) * ∫ y, ‖x - y‖⁻¹ * σ y := by
    rw [hs (fun y => ‖a • x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y)))]
    have he : (fun y : Spatial.EuclideanSpace3 =>
        ‖a • x - a • y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • (a • y)))) =
        (fun y => (a⁻¹ * b ^ 2) * (‖x - y‖⁻¹ * σ y)) := by
      funext y
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev,
        smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      ring
    rw [he, integral_const_mul]
    field_simp [ha.ne']
  unfold realCoulombPairing
  rw [hs (fun x => b ^ 2 * ρ (a⁻¹ • x) *
    ∫ y, ‖x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y)))]
  have he : (fun x : Spatial.EuclideanSpace3 =>
      b ^ 2 * ρ (a⁻¹ • (a • x)) *
        ∫ y, ‖a • x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y))) =
      (fun x => (b ^ 4 * a ^ 2) * (ρ x * ∫ y, ‖x - y‖⁻¹ * σ y)) := by
    funext x
    rw [hi, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    ring
  rw [he, integral_const_mul]
  ring

/-- The transported direction uses exactly the same pointwise amplitude as Q. -/
theorem pekarUnitLinearizedTransport_zeroth_ae (h : SobolevRealWeakSpace 1) :
    (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (pekarUnitChoquardAmplitude : ℂ) *
        h.val (SobolevMultiIndex.zero 1) (pekarUnitChoquardScale⁻¹ • x)) := by
  let a := pekarUnitChoquardScale
  let c := pekarUnitLinearizedTransportFactor
  let u := h.val (SobolevMultiIndex.zero 1)
  have hclass : (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)).val
      (SobolevMultiIndex.zero 1) = c • dilationUnitary a pekarUnitChoquardScale_pos u := by
    have he := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_smul_of_tower c
      (sobolevDilation a pekarUnitChoquardScale_pos (SobolevRealWeakSpace.toComplex h))
    exact he.trans (congrArg (fun v : Spatial.OnePhonon => c • v)
      (sobolevDilation_zeroth a pekarUnitChoquardScale_pos (SobolevRealWeakSpace.toComplex h)))
  rw [hclass]
  filter_upwards [Lp.coeFn_smul c (dilationUnitary a pekarUnitChoquardScale_pos u),
    dilationClass_ae a pekarUnitChoquardScale_pos u] with x hc hd
  rw [hc]
  change c • dilationClass a pekarUnitChoquardScale_pos u x = _
  rw [hd]
  change (c : ℂ) * ((dilationAmplitude a : ℂ) * u (a⁻¹ • x)) =
    (pekarUnitChoquardAmplitude : ℂ) * u (a⁻¹ • x)
  have hA : dilationAmplitude a ≠ 0 := (Real.rpow_pos_of_pos pekarUnitChoquardScale_pos _).ne'
  have hcoef : c * dilationAmplitude a = pekarUnitChoquardAmplitude :=
    div_mul_cancel₀ _ hA
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoef]

/-- Exact cross-density covariance, on the actual L² representatives. -/
theorem pekarUnitLinearizedTransport_crossDensity_ae (h : SobolevRealWeakSpace 1) :
    sobolevCrossDensity pekarUnitChoquard
      (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)) =ᵐ[volume]
      (fun x => pekarUnitChoquardAmplitude ^ 2 *
        sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h)
          (pekarUnitChoquardScale⁻¹ • x)) := by
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure Spatial.EuclideanSpace3)
      (inv_ne_zero pekarUnitChoquardScale_pos.ne')).ae pekarCenteredRepresentative_ae
  filter_upwards [pekarUnitChoquard_zeroth_ae,
    pekarUnitLinearizedTransport_zeroth_ae h, hp] with x hQ hh hψ
  unfold sobolevCrossDensity
  rw [hQ, hh, hψ]
  unfold pekarUnitChoquardRepresentative
  let b := pekarUnitChoquardAmplitude
  let v := pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x)
  let w := h.val (SobolevMultiIndex.zero 1) (pekarUnitChoquardScale⁻¹ • x)
  change (star ((b : ℂ) * v) * ((b : ℂ) * w)).re = b ^ 2 * (star v * w).re
  have he : star ((b : ℂ) * v) * ((b : ℂ) * w) =
      ((b ^ 2 : ℝ) : ℂ) * (star v * w) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma coulombPairing_congr_ae {ρ σ ρ' σ' : Spatial.EuclideanSpace3 → ℝ}
    (hρ : ρ =ᵐ[volume] ρ') (hσ : σ =ᵐ[volume] σ') :
    realCoulombPairing ρ σ = realCoulombPairing ρ' σ' := by
  unfold realCoulombPairing
  apply integral_congr_ae
  filter_upwards [hρ] with x hx
  rw [hx]
  congr 1
  apply integral_congr_ae
  exact hσ.mono (fun y hy => congrArg (fun z => ‖x - y‖⁻¹ * z) hy)

/-- The actual mixed nonlocal term obeys the precise normalization scaling. -/
theorem pekarUnitLinearizedTransport_coulomb_pairing (h k : SobolevRealWeakSpace 1) :
    realCoulombPairing
      (sobolevCrossDensity pekarUnitChoquard
        (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport h)))
      (sobolevCrossDensity pekarUnitChoquard
        (SobolevRealWeakSpace.toComplex (pekarUnitLinearizedTransport k))) =
      (pekarUnitChoquardAmplitude ^ 4 * pekarUnitChoquardScale ^ 5) *
        realCoulombPairing
          (sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex h))
          (sobolevCrossDensity pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k)) := by
  rw [coulombPairing_congr_ae (pekarUnitLinearizedTransport_crossDensity_ae h)
    (pekarUnitLinearizedTransport_crossDensity_ae k)]
  exact realCoulombPairing_rescale pekarUnitChoquardScale pekarUnitChoquardScale_pos _ _ _

end Spatial.Analysis
