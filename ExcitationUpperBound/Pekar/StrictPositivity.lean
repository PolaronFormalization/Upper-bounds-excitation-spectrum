import ExcitationUpperBound.Pekar.YukawaIdentification
import ExcitationUpperBound.Pekar.PotentialPositive
import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionPositivity

/-! The actual continuous Yukawa representative of a nonnegative real Pekar
minimizer is strictly positive at every point, not merely almost everywhere. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The ordinary, everywhere absolutely convergent Yukawa integral. -/
def pekarMinimizerRepresentative (u : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) : ℂ :=
  yukawaConvolution (-3 * pekarMassEnergy 1) (pekarPotentialElectron u) x

lemma continuous_pekarMinimizerRepresentative (u : SobolevWeakSpace 1) :
    Continuous (pekarMinimizerRepresentative u) := continuous_pekar_minimizer_yukawa u

lemma pekarMinimizerRepresentative_ae (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] pekarMinimizerRepresentative u :=
  pekar_minimizer_yukawa_ae u hmass henergy

private lemma representative_eq_real_source (u : SobolevWeakSpace 1)
    (hreal : ∀ᵐ y ∂volume, (pekarPotentialElectron u y).im = 0)
    (x : Spatial.EuclideanSpace3) :
    pekarMinimizerRepresentative u x =
      yukawaConvolution (-3 * pekarMassEnergy 1)
        (fun y => ((pekarPotentialElectron u y).re : ℂ)) x := by
  apply integral_congr_ae
  filter_upwards [hreal] with y hy
  have he : pekarPotentialElectron u y = ((pekarPotentialElectron u y).re : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simpa only [Complex.ofReal_im] using hy
  exact congrArg (fun z : ℂ => (yukawaKernel (-3 * pekarMassEnergy 1) (x - y) : ℂ) * z) he

/-- Strict positivity of the same actual continuous ordinary integral. -/
theorem pekarMinimizerRepresentative_re_pos (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) : 0 < (pekarMinimizerRepresentative u x).re := by
  obtain ⟨hfi, hfp, hfne, hfre⟩ := pekarPotentialElectron_real_nonneg_nonzero u hmass hreal hpos
  rw [representative_eq_real_source u hfi x]
  exact yukawaConvolution_ofReal_re_pos pekar_multiplier_mu_pos
    (pekarPotentialElectron_re_memLp u) hfp hfre x

lemma pekarMinimizerRepresentative_im (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) : (pekarMinimizerRepresentative u x).im = 0 := by
  have hfi := (pekarPotentialElectron_real_nonneg_nonzero u hmass hreal hpos).1
  rw [representative_eq_real_source u hfi x]
  exact yukawaConvolution_ofReal_im _ _ _

/-- An actual real continuous strictly positive representative of the original
zeroth L² class, with all hypotheses stated on that same class. -/
theorem exists_pekar_strictly_positive_representative (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    ∃ f : Spatial.EuclideanSpace3 → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (f x : ℂ)) := by
  refine ⟨fun x => (pekarMinimizerRepresentative u x).re,
    Complex.continuous_re.comp (continuous_pekarMinimizerRepresentative u),
    pekarMinimizerRepresentative_re_pos u hmass hreal hpos, ?_⟩
  filter_upwards [pekarMinimizerRepresentative_ae u hmass henergy] with x hx
  rw [hx]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simpa only [Complex.ofReal_im] using pekarMinimizerRepresentative_im u hmass hreal hpos x

end Spatial.Analysis
