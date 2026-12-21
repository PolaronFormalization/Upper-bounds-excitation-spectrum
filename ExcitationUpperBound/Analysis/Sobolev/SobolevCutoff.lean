import ExcitationUpperBound.Analysis.Sobolev.SobolevMultiplication
import ExcitationUpperBound.Analysis.CutoffLeibnizConvergence

/-! The actual fixed spatial cutoffs preserve the existing weak Sobolev graph
and converge in its Hilbert graph norm. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- The fixed smooth cutoff applied by the already proved weak Leibniz rule. -/
def sobolevCutoff (m : ℕ) (R : ℝ) (hR : 0 < R) (g : SobolevWeakSpace m) : SobolevWeakSpace m :=
  sobolevMultiplication (fun y => (spatialCutoff R y : ℂ)) (contDiff_complex_spatialCutoff R)
    (fun β => spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree)
    (fun β => spatialCutoffDerivativeConstant_bound β R hR) g

lemma sobolevCutoff_coordinate (m : ℕ) (R : ℝ) (hR : 0 < R)
    (g : SobolevWeakSpace m) (β : SobolevMultiIndex m) :
    (sobolevCutoff m R hR g).val β = cutoffLeibnizCoordinate β R hR g.val := rfl

lemma sobolevCutoff_zeroth (m : ℕ) (R : ℝ) (hR : 0 < R) (g : SobolevWeakSpace m) :
    (sobolevCutoff m R hR g).val (SobolevMultiIndex.zero m) =
      cutoffLp 2 R (g.val (SobolevMultiIndex.zero m)) := by
  rw [sobolevCutoff_coordinate]
  simp only [cutoffLeibnizCoordinate, SobolevMultiIndex.lowerBox_zero,
    Finset.sum_singleton, SobolevMultiIndex.chooseCoeff_self, one_nsmul,
    SobolevMultiIndex.subIndex_self, spatialCutoffDerivativeMultiplier_zero]

lemma sobolevCutoff_tendsto (m : ℕ) (g : SobolevWeakSpace m) :
    Tendsto (fun n : ℕ => sobolevCutoff m ((n : ℝ) + 1) (by positivity) g) atTop (𝓝 g) := by
  apply tendsto_subtype_rng.mpr
  have hc : Tendsto (fun n : ℕ => fun β : SobolevMultiIndex m =>
      cutoffLeibnizCoordinate β ((n : ℝ) + 1) (by positivity) g.val)
      atTop (𝓝 (fun β : SobolevMultiIndex m => g.val β)) :=
    tendsto_pi_nhds.mpr (fun β => cutoffLeibnizCoordinate_tendsto β g.val)
  have ht := ((PiLp.continuous_toLp 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)).tendsto
    (fun β : SobolevMultiIndex m => g.val β)).comp hc
  exact ht

lemma norm_sobolevCutoff_sub_tendsto (m : ℕ) (g : SobolevWeakSpace m) :
    Tendsto (fun n : ℕ => ‖sobolevCutoff m ((n : ℝ) + 1) (by positivity) g - g‖)
      atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    ((sobolevCutoff_tendsto m g).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => g) atTop (𝓝 g))).norm

end Spatial.Analysis
