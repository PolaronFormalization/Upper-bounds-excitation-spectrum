import ExcitationUpperBound.Analysis.Sobolev.SobolevProductExtension
import Mathlib.MeasureTheory.Function.Holder

/-! The actual zeroth representative of the bounded Sobolev product is L¹.
This is the exact density input for the Coulomb derivative theorem. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem sobolevProduct_integrable {m : ℕ} (hm : 2 ≤ m)
    (u v : SobolevWeakSpace m) :
    Integrable ((sobolevProduct hm u v).val (SobolevMultiIndex.zero m)) volume := by
  have hi : Integrable (fun x =>
      u.val (SobolevMultiIndex.zero m) x * v.val (SobolevMultiIndex.zero m) x)
      volume := (Lp.memLp (u.val (SobolevMultiIndex.zero m))).integrable_mul
        (Lp.memLp (v.val (SobolevMultiIndex.zero m)))
  exact hi.congr (sobolevProduct_zeroth_ae hm u v).symm

end Spatial.Analysis
