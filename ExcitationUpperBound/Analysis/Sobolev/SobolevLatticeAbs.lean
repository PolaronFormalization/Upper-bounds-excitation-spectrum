import ExcitationUpperBound.Analysis.Sobolev.SobolevLattice

/-! The exact lattice identity holds in the original weak graph, so all
weak coordinates satisfy it, including on contact sets. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma sobolevMax_eq_min_add_abs (f g : SobolevRealWeakSpace 1) :
    sobolevMax f g = sobolevMin f g + sobolevRealAbs (f - g) := by
  have he : SobolevRealWeakSpace.toComplex (sobolevMax f g) =
      SobolevRealWeakSpace.toComplex (sobolevMin f g + sobolevRealAbs (f - g)) := by
    apply sobolevWeakSpace_zeroth_injective 1
    apply Lp.ext
    filter_upwards [sobolevMax_zeroth_ae f g, sobolevMin_zeroth_ae f g,
      sobolevRealAbs_zeroth_ae (f - g),
      Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1)) (g.val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_add ((sobolevMin f g).val (SobolevMultiIndex.zero 1))
        ((sobolevRealAbs (f - g)).val (SobolevMultiIndex.zero 1))] with x hmax hmin ha hd hs
    change (sobolevMax f g).val (SobolevMultiIndex.zero 1) x =
      ((sobolevMin f g).val (SobolevMultiIndex.zero 1) +
        (sobolevRealAbs (f - g)).val (SobolevMultiIndex.zero 1)) x
    change (f - g).val (SobolevMultiIndex.zero 1) x =
      f.val (SobolevMultiIndex.zero 1) x - g.val (SobolevMultiIndex.zero 1) x at hd
    rw [hd, Complex.sub_re] at ha
    simp only [Pi.add_apply] at hs
    rw [hs, hmax, hmin, ha, ← Complex.ofReal_add]
    congr 1
    rcases le_total (f.val (SobolevMultiIndex.zero 1) x).re
      (g.val (SobolevMultiIndex.zero 1) x).re with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  exact congrArg (fun v : SobolevWeakSpace 1 => v.val) he |> Subtype.ext

end Spatial.Analysis
