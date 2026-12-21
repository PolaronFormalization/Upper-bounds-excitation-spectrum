import ExcitationUpperBound.Analysis.Sobolev.SobolevProductExtension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Bilinearity and continuity of multiplication in the original weak graph. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma sobolevProduct_comm {m : ℕ} (hm : 2 ≤ m) (u v : SobolevWeakSpace m) :
    sobolevProduct hm u v = sobolevProduct hm v u := by
  apply sobolevWeakSpace_zeroth_injective m
  apply Lp.ext
  filter_upwards [sobolevProduct_zeroth_ae hm u v,
    sobolevProduct_zeroth_ae hm v u] with x huv hvu
  rw [huv, hvu]
  exact mul_comm _ _

lemma sobolevProduct_add_left {m : ℕ} (hm : 2 ≤ m)
    (u v w : SobolevWeakSpace m) :
    sobolevProduct hm (u + v) w = sobolevProduct hm u w + sobolevProduct hm v w := by
  apply sobolevWeakSpace_zeroth_injective m
  change (sobolevProduct hm (u + v) w).val (SobolevMultiIndex.zero m) =
    (sobolevProduct hm u w).val (SobolevMultiIndex.zero m) +
      (sobolevProduct hm v w).val (SobolevMultiIndex.zero m)
  apply Lp.ext
  filter_upwards [sobolevProduct_zeroth_ae hm (u + v) w,
    sobolevProduct_zeroth_ae hm u w, sobolevProduct_zeroth_ae hm v w,
    Lp.coeFn_add (u.val (SobolevMultiIndex.zero m)) (v.val (SobolevMultiIndex.zero m)),
    Lp.coeFn_add ((sobolevProduct hm u w).val (SobolevMultiIndex.zero m))
      ((sobolevProduct hm v w).val (SobolevMultiIndex.zero m))]
    with x huv hu hv hsum hprod
  simp only [Pi.add_apply] at hsum hprod
  rw [huv, hprod, hu, hv]
  change (u.val (SobolevMultiIndex.zero m) + v.val (SobolevMultiIndex.zero m)) x *
    w.val (SobolevMultiIndex.zero m) x = _
  rw [hsum]
  ring

lemma sobolevProduct_smul_left {m : ℕ} (hm : 2 ≤ m) (c : ℂ)
    (u v : SobolevWeakSpace m) :
    sobolevProduct hm (c • u) v = c • sobolevProduct hm u v := by
  apply sobolevWeakSpace_zeroth_injective m
  change (sobolevProduct hm (c • u) v).val (SobolevMultiIndex.zero m) =
    c • (sobolevProduct hm u v).val (SobolevMultiIndex.zero m)
  apply Lp.ext
  filter_upwards [sobolevProduct_zeroth_ae hm (c • u) v,
    sobolevProduct_zeroth_ae hm u v,
    Lp.coeFn_smul c (u.val (SobolevMultiIndex.zero m)),
    Lp.coeFn_smul c ((sobolevProduct hm u v).val (SobolevMultiIndex.zero m))]
    with x hcu hu hscalar hprod
  simp only [Pi.smul_apply] at hscalar hprod
  rw [hcu, hprod, hu]
  change (c • u.val (SobolevMultiIndex.zero m)) x *
    v.val (SobolevMultiIndex.zero m) x = _
  rw [hscalar]
  simp only [smul_eq_mul]
  ring

lemma sobolevProduct_add_right {m : ℕ} (hm : 2 ≤ m)
    (u v w : SobolevWeakSpace m) :
    sobolevProduct hm u (v + w) = sobolevProduct hm u v + sobolevProduct hm u w := by
  rw [sobolevProduct_comm hm u (v + w), sobolevProduct_add_left,
    sobolevProduct_comm hm v u, sobolevProduct_comm hm w u]

lemma sobolevProduct_smul_right {m : ℕ} (hm : 2 ≤ m) (c : ℂ)
    (u v : SobolevWeakSpace m) :
    sobolevProduct hm u (c • v) = c • sobolevProduct hm u v := by
  rw [sobolevProduct_comm hm u (c • v), sobolevProduct_smul_left,
    sobolevProduct_comm hm v u]

/-- The actual graph multiplication is a bounded complex bilinear map. -/
theorem isBoundedBilinearMap_sobolevProduct {m : ℕ} (hm : 2 ≤ m) :
    IsBoundedBilinearMap ℂ (fun p : SobolevWeakSpace m × SobolevWeakSpace m =>
      sobolevProduct hm p.1 p.2) where
  add_left := sobolevProduct_add_left hm
  smul_left := sobolevProduct_smul_left hm
  add_right := sobolevProduct_add_right hm
  smul_right := sobolevProduct_smul_right hm
  bound := by
    refine ⟨sobolevCompactProductConstant m + 1, by
      linarith [sobolevCompactProductConstant_nonneg m], ?_⟩
    intro u v
    exact (sobolevProduct_norm_le hm u v).trans (by
      nlinarith [norm_nonneg u, norm_nonneg v, mul_nonneg (norm_nonneg u) (norm_nonneg v)])

 theorem continuous_sobolevProduct {m : ℕ} (hm : 2 ≤ m) :
    Continuous (fun p : SobolevWeakSpace m × SobolevWeakSpace m =>
      sobolevProduct hm p.1 p.2) :=
  (isBoundedBilinearMap_sobolevProduct hm).continuous

end Spatial.Analysis
