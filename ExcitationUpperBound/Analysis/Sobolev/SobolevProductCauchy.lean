import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactProductAlgebra
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactProductBound

/-! Completion of compact products in the original Sobolev graph.
Pointwise identification of the completed product is a separate assertion. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- Two convergent compact-core sequences have Cauchy products in the
actual admitted-order Sobolev norm. -/
theorem cauchySeq_compactTestToSobolev_product {m : ℕ} (hm : 2 ≤ m)
    (f g : ℕ → CompactSchwartzTest) (u v : SobolevWeakSpace m)
    (hf : Tendsto (fun n => compactTestToSobolev m (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => compactTestToSobolev m (g n)) atTop (𝓝 v)) :
    CauchySeq (fun n => compactTestToSobolev m (CompactSchwartzTest.mul (f n) (g n))) := by
  let F := fun n => compactTestToSobolev m (f n)
  let G := fun n => compactTestToSobolev m (g n)
  let P := fun n => compactTestToSobolev m (CompactSchwartzTest.mul (f n) (g n))
  let C := sobolevCompactProductConstant m
  have hb (n k : ℕ) : ‖P n - P k‖ ≤
      C * ‖F n - F k‖ * ‖G n‖ + C * ‖F k‖ * ‖G n - G k‖ := by
    change ‖compactTestToSobolev m (CompactSchwartzTest.mul (f n) (g n)) -
      compactTestToSobolev m (CompactSchwartzTest.mul (f k) (g k))‖ ≤ _
    rw [compactTestToSobolev_product_difference]
    have h1 := compactTest_sobolev_product_norm_le hm
      (CompactSchwartzTest.add (f n) (CompactSchwartzTest.smul (-1) (f k))) (g n)
    have h2 := compactTest_sobolev_product_norm_le hm (f k)
      (CompactSchwartzTest.add (g n) (CompactSchwartzTest.smul (-1) (g k)))
    rw [compactTestToSobolev_difference] at h1 h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have ht1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop (atTop : Filter ℕ) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have ht2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop (atTop : Filter ℕ) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hf1 : Tendsto (fun p : ℕ × ℕ => F p.1) atTop (𝓝 u) := hf.comp ht1
  have hf2 : Tendsto (fun p : ℕ × ℕ => F p.2) atTop (𝓝 u) := hf.comp ht2
  have hg1 : Tendsto (fun p : ℕ × ℕ => G p.1) atTop (𝓝 v) := hg.comp ht1
  have hg2 : Tendsto (fun p : ℕ × ℕ => G p.2) atTop (𝓝 v) := hg.comp ht2
  have hzero : Tendsto (fun p : ℕ × ℕ =>
      C * ‖F p.1 - F p.2‖ * ‖G p.1‖ + C * ‖F p.2‖ * ‖G p.1 - G p.2‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, zero_add] using
      ((tendsto_const_nhds.mul (hf1.sub hf2).norm).mul hg1.norm).add
        ((tendsto_const_nhds.mul hf2.norm).mul (hg1.sub hg2).norm)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [dist_eq_norm] using
    squeeze_zero (fun p : ℕ × ℕ => norm_nonneg (P p.1 - P p.2))
      (fun p : ℕ × ℕ => hb p.1 p.2) hzero

/-- Completeness gives an actual graph limit, with the same multiplication
constant as on the compact core. -/
theorem exists_sobolev_compact_product_limit {m : ℕ} (hm : 2 ≤ m)
    (f g : ℕ → CompactSchwartzTest) (u v : SobolevWeakSpace m)
    (hf : Tendsto (fun n => compactTestToSobolev m (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => compactTestToSobolev m (g n)) atTop (𝓝 v)) :
    ∃ w : SobolevWeakSpace m,
      Tendsto (fun n => compactTestToSobolev m (CompactSchwartzTest.mul (f n) (g n)))
        atTop (𝓝 w) ∧
      ‖w‖ ≤ sobolevCompactProductConstant m * ‖u‖ * ‖v‖ := by
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_compactTestToSobolev_product hm f g u v hf hg)
  refine ⟨w, hw, ?_⟩
  exact le_of_tendsto_of_tendsto hw.norm
    ((tendsto_const_nhds.mul hf.norm).mul hg.norm)
    (Eventually.of_forall (fun n => compactTest_sobolev_product_norm_le hm (f n) (g n)))

end Spatial.Analysis
