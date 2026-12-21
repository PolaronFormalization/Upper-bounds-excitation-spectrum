import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem lpTranslation_sobolev_axis_hasDerivAt_at (u : SobolevWeakSpace 1)
    (j : Fin 3) (a : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lpTranslation 2 (a+s • momentumAxis j)
      (u.val (SobolevMultiIndex.zero 1)))
      (-lpTranslation 2 (a+t • momentumAxis j) (u.val (sobolevFirstIndex j))) t := by
  have hz := lpTranslation_sobolev_axis_hasDerivAt u j (a+t • momentumAxis j)
  have hz' : HasDerivAt (fun s : ℝ => lpTranslation 2 ((a+t • momentumAxis j)+s • momentumAxis j)
      (u.val (SobolevMultiIndex.zero 1)))
      (-lpTranslation 2 (a+t • momentumAxis j) (u.val (sobolevFirstIndex j))) (t-t) := by
    simpa only [sub_self] using hz
  have hs : HasDerivAt (fun s : ℝ => s-t) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hp := hz'.scomp (h := fun s : ℝ => s-t) t hs
  convert hp using 1
  · funext s
    congr 1
    rw [sub_smul]
    abel
  · simp

theorem lpTranslation_sobolev_axis_lipschitz (u : SobolevWeakSpace 1)
    (j : Fin 3) (a : Spatial.EuclideanSpace3) :
    LipschitzWith ‖u.val (sobolevFirstIndex j)‖₊
      (fun t : ℝ => lpTranslation 2 (a+t • momentumAxis j) (u.val (SobolevMultiIndex.zero 1))) := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun t => (lpTranslation_sobolev_axis_hasDerivAt_at u j a t).differentiableAt)
  intro t
  rw [(lpTranslation_sobolev_axis_hasDerivAt_at u j a t).deriv]
  simp only [nnnorm_neg,LinearIsometry.nnnorm_map,le_refl]

end Spatial.Analysis
