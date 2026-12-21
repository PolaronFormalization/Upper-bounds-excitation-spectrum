import ExcitationUpperBound.Pekar.QuarticAnalyticBounds
import ExcitationUpperBound.Pekar.Minimizers.CenteredReferenceProperties
import ExcitationUpperBound.Pekar.Electron.ElectronPotentialForm

/-! The literal blueprint B_V=‖V_φ−λ‖∞, on its canonical L∞ class.
Here V_φ=−U_ψ and λ=3e(1), with the original potential normalization. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (∞ : ENNReal)) := ⟨by simp⟩

def pekarQuarticShiftCoefficient (x : Spatial.EuclideanSpace3) : ℂ :=
  -pekarCoulombPotential pekarCenteredMinimizer x - (3 * pekarMassEnergy 1 : ℝ)

lemma pekarQuarticShift_memLp :
    MemLp pekarQuarticShiftCoefficient ∞ (volume : Measure Spatial.EuclideanSpace3) := by
  unfold pekarQuarticShiftCoefficient
  change MemLp ((-pekarCoulombPotential pekarCenteredMinimizer) -
    (fun _ : Spatial.EuclideanSpace3 => ((3 * pekarMassEnergy 1 : ℝ) : ℂ))) ∞
    (volume : Measure Spatial.EuclideanSpace3)
  simpa only [Pi.neg_apply, Pi.sub_apply] using
    (pekarCoulombPotential_memLp_top pekarCenteredMinimizer).neg.sub
      (memLp_top_const ((3 * pekarMassEnergy 1 : ℝ) : ℂ))

def pekarQuarticBV : ℝ := ‖pekarQuarticShift_memLp.toLp pekarQuarticShiftCoefficient‖

lemma pekarQuarticBV_nonneg : 0 ≤ pekarQuarticBV := norm_nonneg _

lemma pekarQuarticShift_ae_bound :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖pekarQuarticShiftCoefficient x‖ ≤ pekarQuarticBV := by
  have hn : pekarQuarticBV =
      (eLpNormEssSup pekarQuarticShiftCoefficient volume).toReal := by
    rw [pekarQuarticBV, Lp.norm_toLp,
      eLpNorm_exponent_top pekarQuarticShift_memLp.aestronglyMeasurable]
  have hlt : eLpNormEssSup pekarQuarticShiftCoefficient volume < ⊤ := by
    have h := pekarQuarticShift_memLp.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top pekarQuarticShift_memLp.aestronglyMeasurable] at h
  filter_upwards [ae_le_eLpNormEssSup
    (f := pekarQuarticShiftCoefficient) (μ := (volume : Measure Spatial.EuclideanSpace3))] with x hx
  rw [hn]
  simpa using ENNReal.toReal_mono hlt.ne hx

private lemma shift_measurable : Measurable pekarQuarticShiftCoefficient :=
  ((pekarCoulombPotential_continuous pekarCenteredMinimizer).neg.sub continuous_const).measurable

def pekarQuarticShiftMultiplier : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier pekarQuarticShiftCoefficient shift_measurable pekarQuarticShift_ae_bound

lemma pekarQuarticShiftMultiplier_norm : ‖pekarQuarticShiftMultiplier‖ ≤ pekarQuarticBV :=
  boundedMultiplier_opNorm_le _ _ pekarQuarticBV_nonneg pekarQuarticShift_ae_bound

lemma pekarQuarticShiftMultiplier_eq (f : Spatial.OnePhonon) :
    pekarQuarticShiftMultiplier f = -pekarPotentialMul pekarCenteredMinimizer f -
      ((3 * pekarMassEnergy 1 : ℝ) : ℂ) • f := by
  apply Lp.ext
  have hm := boundedMultiplier_ae pekarQuarticShiftCoefficient shift_measurable
    pekarQuarticShift_ae_bound f
  filter_upwards [hm, pekarPotentialMul_ae pekarCenteredMinimizer f,
    Lp.coeFn_neg (pekarPotentialMul pekarCenteredMinimizer f),
    Lp.coeFn_smul ((3 * pekarMassEnergy 1 : ℝ) : ℂ) f,
    Lp.coeFn_sub (-pekarPotentialMul pekarCenteredMinimizer f)
      (((3 * pekarMassEnergy 1 : ℝ) : ℂ) • f)] with x hx hp hn hs hd
  change pekarQuarticShiftCoefficient x • f x = pekarQuarticShiftMultiplier f x at hx
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at hn hs hd
  rw [← hx, hd, hn, hp, hs]
  change pekarQuarticShiftCoefficient x * f x =
    -(pekarCoulombPotential pekarCenteredMinimizer x * f x) -
      ((3 * pekarMassEnergy 1 : ℝ) : ℂ) * f x
  unfold pekarQuarticShiftCoefficient
  ring

lemma pekarQuarticShift_pairing_bound (f : Spatial.OnePhonon) :
    |⟪pekarQuarticShiftMultiplier f, f⟫_ℝ| ≤ pekarQuarticBV * ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖pekarQuarticShiftMultiplier f‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ (pekarQuarticBV * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right
      ((pekarQuarticShiftMultiplier.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right pekarQuarticShiftMultiplier_norm (norm_nonneg _)))
      (norm_nonneg _)
    _ = _ := by ring

lemma pekarQuartic_electron_form_shift (z : SobolevWeakSpace 1) :
    pekarElectronForm pekarCenteredMinimizer z = sobolevGradientNorm z ^ 2 +
      ⟪pekarQuarticShiftMultiplier (z.val (SobolevMultiIndex.zero 1)),
        z.val (SobolevMultiIndex.zero 1)⟫_ℝ := by
  rw [pekarElectronForm_eq_potential, pekarQuarticShiftMultiplier_eq,
    inner_sub_left (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ)]
  have hs : (((3 * pekarMassEnergy 1 : ℝ) : ℂ) • z.val (SobolevMultiIndex.zero 1)) =
      (3 * pekarMassEnergy 1 : ℝ) • z.val (SobolevMultiIndex.zero 1) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) (E := Spatial.OnePhonon) _ _).symm
  rw [hs, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

end Spatial.Analysis
