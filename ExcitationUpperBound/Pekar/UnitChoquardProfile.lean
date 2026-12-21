import ExcitationUpperBound.Pekar.Minimizers.CenteredReferenceProperties
import ExcitationUpperBound.Analysis.Sobolev.SobolevDilation

/-! The unit-multiplier Choquard profile is an explicit rescaling of the
single actual centered Pekar minimizer. This is not the differently scaled
initial-value Volterra profile. No equation is assumed or asserted here. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace Spatial.Analysis

/-- The prescribed length scale √μ, with μ = −3 eᴾᵉᵏ. -/
def pekarUnitChoquardScale : ℝ := Real.sqrt (-3 * pekarMassEnergy 1)

lemma pekarUnitChoquardScale_pos : 0 < pekarUnitChoquardScale := by
  apply Real.sqrt_pos.mpr
  linarith [pekarMassEnergy_one_neg]

/-- The exact source amplitude √c/μ, c=1/(2π). -/
def pekarUnitChoquardAmplitude : ℝ :=
  Real.sqrt (1 / (2 * Real.pi)) / (-3 * pekarMassEnergy 1)

lemma pekarUnitChoquardAmplitude_pos : 0 < pekarUnitChoquardAmplitude := by
  apply div_pos (Real.sqrt_pos.mpr (by positivity))
  linarith [pekarMassEnergy_one_neg]

/-- The literal source formula Q(x)=√c/μ ψ(x/√μ). -/
def pekarUnitChoquardRepresentative (x : Spatial.EuclideanSpace3) : ℂ :=
  (pekarUnitChoquardAmplitude : ℂ) *
    pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x)

lemma pekarUnitChoquardRepresentative_contDiff :
    ContDiff ℝ ∞ pekarUnitChoquardRepresentative := by
  have hs : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 =>
      pekarUnitChoquardScale⁻¹ • x) :=
    by
      have hfun : ((fun _ : Spatial.EuclideanSpace3 => pekarUnitChoquardScale⁻¹) •
          (id : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3)) =
          (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardScale⁻¹ • x) := by
        funext x
        rfl
      rw [← hfun]
      exact contDiff_const.smul contDiff_id
  exact contDiff_const.mul (pekarCenteredRepresentative_contDiff.comp hs)

lemma pekarUnitChoquardRepresentative_im (x : Spatial.EuclideanSpace3) :
    (pekarUnitChoquardRepresentative x).im = 0 := by
  simp only [pekarUnitChoquardRepresentative, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, pekarCenteredRepresentative_im, mul_zero, zero_mul, add_zero]

lemma pekarUnitChoquardRepresentative_re_pos (x : Spatial.EuclideanSpace3) :
    0 < (pekarUnitChoquardRepresentative x).re := by
  change 0 < ((pekarUnitChoquardAmplitude : ℂ) *
    pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos pekarUnitChoquardAmplitude_pos (pekarCenteredRepresentative_pos _)

lemma pekarUnitChoquardRepresentative_radial (x y : Spatial.EuclideanSpace3)
    (hxy : ‖x‖ = ‖y‖) :
    pekarUnitChoquardRepresentative x = pekarUnitChoquardRepresentative y := by
  unfold pekarUnitChoquardRepresentative
  rw [pekarCenteredRepresentative_radial (pekarUnitChoquardScale⁻¹ • x)
    (pekarUnitChoquardScale⁻¹ • y) (by simp only [norm_smul, hxy])]

lemma pekarUnitChoquardRepresentative_strict_radial {x y : Spatial.EuclideanSpace3}
    (hxy : ‖x‖ < ‖y‖) :
    (pekarUnitChoquardRepresentative y).re < (pekarUnitChoquardRepresentative x).re := by
  have hs := pekarCenteredRepresentative_strict_radial
    (x := pekarUnitChoquardScale⁻¹ • x) (y := pekarUnitChoquardScale⁻¹ • y)
    (by
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr pekarUnitChoquardScale_pos)]
      exact mul_lt_mul_of_pos_left hxy (inv_pos.mpr pekarUnitChoquardScale_pos))
  change ((pekarUnitChoquardAmplitude : ℂ) *
    pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • y)).re <
    ((pekarUnitChoquardAmplitude : ℂ) *
      pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_lt_mul_of_pos_left hs pekarUnitChoquardAmplitude_pos

/-- The profile's actual H¹ vector, using only the already verified original
Sobolev dilation and scalar action. -/
def pekarUnitChoquard : SobolevWeakSpace 1 :=
  (pekarUnitChoquardAmplitude / dilationAmplitude pekarUnitChoquardScale) •
    sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos pekarCenteredMinimizer

lemma pekarUnitChoquard_zeroth_ae :
    pekarUnitChoquard.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      pekarUnitChoquardRepresentative := by
  let a := pekarUnitChoquardScale
  let b := pekarUnitChoquardAmplitude
  have ha : 0 < a := pekarUnitChoquardScale_pos
  have hA : dilationAmplitude a ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure Spatial.EuclideanSpace3) (inv_ne_zero ha.ne')).ae
    pekarCenteredRepresentative_ae
  have he : pekarUnitChoquard.val (SobolevMultiIndex.zero 1) =
      (b / dilationAmplitude a) • dilationUnitary a ha
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) := by
    change (b / dilationAmplitude a) •
      (sobolevDilation a ha pekarCenteredMinimizer).val (SobolevMultiIndex.zero 1) = _
    rw [sobolevDilation_zeroth]
  rw [he]
  filter_upwards [Lp.coeFn_smul (b / dilationAmplitude a)
      (dilationUnitary a ha (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))),
    dilationClass_ae a ha (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)), hp]
      with x hs hd hp
  rw [hs]
  change (b / dilationAmplitude a) • dilationClass a ha
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) x = _
  rw [hd]
  change (b / dilationAmplitude a) • ((dilationAmplitude a : ℂ) •
    pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) (a⁻¹ • x)) = _
  rw [hp]
  change (b / dilationAmplitude a) • ((dilationAmplitude a : ℂ) •
    pekarCenteredRepresentative (a⁻¹ • x)) =
      (b : ℂ) * pekarCenteredRepresentative (a⁻¹ • x)
  simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul, ← mul_assoc]
  rw [div_mul_cancel₀ b hA]

lemma pekarUnitChoquardRepresentative_memLp_two :
    MemLp pekarUnitChoquardRepresentative 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_congr_ae pekarUnitChoquard_zeroth_ae).mp (Lp.memLp _)

end Spatial.Analysis
