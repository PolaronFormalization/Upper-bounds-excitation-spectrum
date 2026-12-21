import ExcitationUpperBound.Analysis.Sobolev.SobolevProductCauchy
import ExcitationUpperBound.Analysis.Sobolev.SobolevProductLimitIdentification
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation

/-! Bounded pointwise multiplication in the original weak Sobolev graph.
The product is the limit of canonical compact products and is identified
almost everywhere with the product of the original zeroth representatives. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- The completed graph contains the literal product of two original H^m
representatives, with the same order-dependent bound as on compact tests. -/
theorem exists_sobolevProduct {m : ℕ} (hm : 2 ≤ m)
    (u v : SobolevWeakSpace m) :
    ∃ w : SobolevWeakSpace m,
      w.val (SobolevMultiIndex.zero m) =ᵐ[volume]
        (fun x => u.val (SobolevMultiIndex.zero m) x *
          v.val (SobolevMultiIndex.zero m) x) ∧
      ‖w‖ ≤ sobolevCompactProductConstant m * ‖u‖ * ‖v‖ := by
  obtain ⟨_, _, f, _, _, _, hf⟩ := exists_sobolevCore_approximation m u
  obtain ⟨_, _, g, _, _, _, hg⟩ := exists_sobolevCore_approximation m v
  obtain ⟨w, hw, hbound⟩ := exists_sobolev_compact_product_limit hm f g u v hf hg
  exact ⟨w, sobolev_product_limit_identification f g u v w hf hg hw, hbound⟩

/-- Canonical multiplication in the existing H^m carrier. -/
def sobolevProduct {m : ℕ} (hm : 2 ≤ m)
    (u v : SobolevWeakSpace m) : SobolevWeakSpace m :=
  Classical.choose (exists_sobolevProduct hm u v)

theorem sobolevProduct_zeroth_ae {m : ℕ} (hm : 2 ≤ m)
    (u v : SobolevWeakSpace m) :
    (sobolevProduct hm u v).val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => u.val (SobolevMultiIndex.zero m) x *
        v.val (SobolevMultiIndex.zero m) x) :=
  (Classical.choose_spec (exists_sobolevProduct hm u v)).1

theorem sobolevProduct_norm_le {m : ℕ} (hm : 2 ≤ m)
    (u v : SobolevWeakSpace m) :
    ‖sobolevProduct hm u v‖ ≤
      sobolevCompactProductConstant m * ‖u‖ * ‖v‖ :=
  (Classical.choose_spec (exists_sobolevProduct hm u v)).2

end Spatial.Analysis
