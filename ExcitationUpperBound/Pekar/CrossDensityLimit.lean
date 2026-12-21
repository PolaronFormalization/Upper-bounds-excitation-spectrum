import ExcitationUpperBound.Analysis.Sobolev.SobolevCrossDensity
import ExcitationUpperBound.Analysis.CutoffLpApproximation
import Mathlib.MeasureTheory.Function.Holder

/-! Local Hölder estimates for the actual cross-density splitting argument. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private local instance : ENNReal.HolderTriple 3 2 (6 / 5) := by
  constructor
  rw [← sixFifths_coe]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  rw [← h2, ← h3, ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1
  norm_num

private lemma crossTail_sum_bound (x a b e δ : ℝ)
    (hx : x ≤ a + b) (ha : a ≤ e) (hb : b < δ / 2) (he : e + δ / 2 < δ) :
    x < δ := by linarith

/-- Only the elementary norm split is needed to put an actual H¹ representative in L³. -/
theorem sobolev_memLp_three (u : SobolevWeakSpace 1) :
    MemLp (u.val (SobolevMultiIndex.zero 1)) 3 volume := by
  let f := u.val (SobolevMultiIndex.zero 1)
  have h2 : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) volume :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have h6 : Integrable (fun x => ‖f x‖ ^ (6 : ℕ)) volume :=
    (sobolev_memLp_six u).integrable_norm_pow (by norm_num)
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable f) (by norm_num) (by norm_num)).mp
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ (3 : ℕ)) volume :=
    (Lp.aestronglyMeasurable f).norm.pow 3
  have hi : Integrable (fun x => ‖f x‖ ^ (3 : ℕ)) volume := by
    apply (h2.add h6).mono' hm
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      change ‖f x‖ ^ (3 : ℕ) ≤ ‖f x‖ ^ (2 : ℕ) + ‖f x‖ ^ (6 : ℕ)
      by_cases hx : ‖f x‖ ≤ 1
      · have h : ‖f x‖ ^ 3 ≤ ‖f x‖ ^ 2 := by
          calc
            _ = ‖f x‖ ^ 2 * ‖f x‖ := by ring
            _ ≤ ‖f x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
            _ = _ := mul_one _
        exact h.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
      · exact (pow_le_pow_right₀ (le_of_not_ge hx) (by norm_num : (3 : ℕ) ≤ 6)).trans
          (le_add_of_nonneg_left (sq_nonneg _)))
  simpa [Real.rpow_ofNat] using hi

/-- If the fixed L³ coefficient vanishes outside a measurable set, the global
product norm is exactly the product norm on its actual restricted measure. -/
lemma lp_product_norm_eq_restrict_of_support
    (f : Lp ℂ 3 (volume : Measure Spatial.EuclideanSpace3)) (r : Spatial.OnePhonon)
    (s : Set Spatial.EuclideanSpace3) (hs : MeasurableSet s)
    (hf : ∀ᵐ x ∂volume, x ∉ s → f x = 0) :
    ‖(f • r : Lp ℂ (6 / 5) volume)‖ =
      ‖(LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 3 s f •
          LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s r :
        Lp ℂ (6 / 5) ((volume : Measure Spatial.EuclideanSpace3).restrict s))‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  calc
    _ = eLpNorm (s.indicator (fun x => f x • r x)) (6 / 5) volume := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_lpSMul (r := (6 / 5 : ℝ≥0∞)) f r, hf] with x hp hz
      change (f • r : Lp ℂ (6 / 5) volume) x = s.indicator (fun x => f x • r x) x
      change (f • r : Lp ℂ (6 / 5) volume) x = f x • r x at hp
      rw [hp]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hz hx, zero_smul]
    _ = eLpNorm (fun x => f x • r x) (6 / 5)
        ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet
    _ = _ := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_lpSMul (r := (6 / 5 : ℝ≥0∞))
          (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 3 s f)
          (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s r),
        LpToLpRestrictCLM_coeFn ℂ s f, LpToLpRestrictCLM_coeFn ℂ s r] with x hp hsf hsr
      exact (hp.trans (congrArg₂ (fun z w : ℂ => z • w) hsf hsr)).symm

/-- A fixed actual L³ cutoff coefficient converts local strong L² convergence
to global strong L^(6/5) product convergence. -/
theorem cutoffLp_product_tendsto_zero
    (f : Lp ℂ 3 (volume : Measure Spatial.EuclideanSpace3))
    (r : ℕ → Spatial.OnePhonon) (R : ℝ) (hR : 0 < R)
    (hr : Tendsto (fun k => LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (Metric.closedBall 0 (2 * R)) (r k)) atTop (𝓝 0)) :
    Tendsto (fun k => (cutoffLp 3 R f • r k : Lp ℂ (6 / 5) volume)) atTop (𝓝 0) := by
  let s := Metric.closedBall (0 : Spatial.EuclideanSpace3) (2 * R)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hsup : ∀ᵐ x ∂volume, x ∉ s → cutoffLp 3 R f x = 0 := by
    filter_upwards [cutoffLp_ae 3 R f] with x hx
    intro hout
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun h => hout (cutoffRepresentative_support hR f h))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (lp_product_norm_eq_restrict_of_support (cutoffLp 3 R f) (r k) s hs hsup).le.trans
      (Lp.norm_smul_le (r := (6 / 5 : ℝ≥0∞)) _ _))
  simpa only [norm_zero, mul_zero] using
    hr.norm.const_mul ‖LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 3 s (cutoffLp 3 R f)‖

/-- The source local/tail argument: a fixed L³ coefficient times a globally
L²-bounded, locally L²-null sequence tends strongly to zero in L^(6/5). -/
theorem lp_three_mul_local_l2_tendsto_zero
    (f : Lp ℂ 3 (volume : Measure Spatial.EuclideanSpace3)) (r : ℕ → Spatial.OnePhonon)
    (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ B : ℝ, 0 < B → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 B) (r k))
        atTop (𝓝 0)) :
    Tendsto (fun k => (f • r k : Lp ℂ (6 / 5) volume)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (norm_nonneg (r 0)).trans (hb 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun k => ha.trans_le (norm_nonneg _))
  · intro δ hδ
    let η := δ / (2 * (M + 1))
    have hη : 0 < η := div_pos hδ (by positivity)
    obtain ⟨N, hN⟩ := ((norm_cutoffLp_sub_tendsto 3 (by norm_num) f).eventually
      (gt_mem_nhds hη)).exists
    let R : ℝ := (N : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let q := cutoffLp 3 R f
    have herror : ‖f - q‖ ≤ η := by
      rw [norm_sub_rev]
      exact hN.le
    have hlocal := cutoffLp_product_tendsto_zero f r R hR (hr (2 * R) (by positivity))
    have hlocal' : ∀ᶠ k in atTop, ‖(q • r k : Lp ℂ (6 / 5) volume)‖ < δ / 2 := by
      simpa only [norm_zero] using hlocal.norm.eventually
        (gt_mem_nhds (by simpa only [norm_zero] using half_pos hδ))
    filter_upwards [hlocal'] with k hk
    have hsplit : (f • r k : Lp ℂ (6 / 5) volume) = (f - q) • r k + q • r k := by
      rw [← Lp.smul_add (r := (6 / 5 : ℝ≥0∞))]
      congr 1
      abel
    have hsmall : η * M + δ / 2 < δ := by
      have he : η * (M + 1) = δ / 2 := by
        dsimp [η]
        field_simp [(show M + 1 ≠ 0 by linarith)]
        <;> ring
      nlinarith
    have hmul : ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ ≤ ‖f - q‖ * ‖r k‖ :=
      Lp.norm_smul_le (r := (6 / 5 : ℝ≥0∞)) (f - q) (r k)
    have hbound : ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ ≤ η * M :=
      hmul.trans (mul_le_mul herror (hb k) (norm_nonneg _) hη.le)
    have htriangle : ‖(f • r k : Lp ℂ (6 / 5) volume)‖ ≤
        ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ + ‖(q • r k : Lp ℂ (6 / 5) volume)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    exact crossTail_sum_bound ‖(f • r k : Lp ℂ (6 / 5) volume)‖
      ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ ‖(q • r k : Lp ℂ (6 / 5) volume)‖
      (η * M) δ htriangle hbound hk hsmall

/-- The actual real cross-density class of the original H¹ representatives
tends to zero under precisely the local L² and global L² bounds used in splitting. -/
theorem sobolevCrossDensity_local_l2_tendsto_zero
    (u : SobolevWeakSpace 1) (r : ℕ → SobolevWeakSpace 1)
    (M : ℝ) (hb : ∀ k, ‖(r k).val (SobolevMultiIndex.zero 1)‖ ≤ M)
    (hr : ∀ B : ℝ, 0 < B → Tendsto (fun k =>
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (Metric.closedBall 0 B)
        ((r k).val (SobolevMultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => (sobolevCrossDensity_memLp_sixFifths u (r k)).toLp
      (sobolevCrossDensity u (r k))) atTop (𝓝 0) := by
  let f := star ((sobolev_memLp_three u).toLp (u.val (SobolevMultiIndex.zero 1)))
  have hp := lp_three_mul_local_l2_tendsto_zero f
    (fun k => (r k).val (SobolevMultiIndex.zero 1)) M hb hr
  have hlim := ((Complex.reCLM.compLpL (6 / 5) (volume : Measure Spatial.EuclideanSpace3)).continuous.tendsto 0).comp hp
  have he (k : ℕ) : Complex.reCLM.compLpL (6 / 5) volume
      (f • (r k).val (SobolevMultiIndex.zero 1) : Lp ℂ (6 / 5) volume) =
      (sobolevCrossDensity_memLp_sixFifths u (r k)).toLp (sobolevCrossDensity u (r k)) := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (p := (6 / 5)) (μ := volume)
        (f • (r k).val (SobolevMultiIndex.zero 1) : Lp ℂ (6 / 5) volume),
      Lp.coeFn_lpSMul (r := (6 / 5 : ℝ≥0∞)) f ((r k).val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_star ((sobolev_memLp_three u).toLp (u.val (SobolevMultiIndex.zero 1))),
      (sobolev_memLp_three u).coeFn_toLp,
      (sobolevCrossDensity_memLp_sixFifths u (r k)).coeFn_toLp] with x hre hmul hstar hu hcross
    change _ = (sobolevCrossDensity u (r k)) x at hcross
    rw [hre, hcross]
    change ((f • (r k).val (SobolevMultiIndex.zero 1) : Lp ℂ (6 / 5) volume) x).re =
      (star (u.val (SobolevMultiIndex.zero 1) x) * (r k).val (SobolevMultiIndex.zero 1) x).re
    change (f • (r k).val (SobolevMultiIndex.zero 1) : Lp ℂ (6 / 5) volume) x =
      f x • (r k).val (SobolevMultiIndex.zero 1) x at hmul
    change f x = star (((sobolev_memLp_three u).toLp (u.val (SobolevMultiIndex.zero 1))) x) at hstar
    rw [hmul, hstar, hu, smul_eq_mul]
  simpa only [Function.comp_def, he, map_zero] using hlim

end Spatial.Analysis
