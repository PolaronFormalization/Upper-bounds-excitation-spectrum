import ExcitationUpperBound.Trial.Electron.ElectronTranslationDerivatives
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Cauchy--Schwarz bounds for actual electron Bochner L² sections,
including different residual Hilbert carriers. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {H K : Type*}
  [NormedAddCommGroup H] [NormedAddCommGroup K]

theorem electron_integral_norm_product_le
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (V : Lp K 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (∫ x, ‖U x‖ * ‖V x‖)≤‖U‖*‖V‖ := by
  let u := (Lp.memLp U).norm.toLp (fun x => ‖U x‖)
  let v := (Lp.memLp V).norm.toLp (fun x => ‖V x‖)
  have he : (∫ x, ‖U x‖*‖V x‖)=⟪u,v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp U).norm.coeFn_toLp,(Lp.memLp V).norm.coeFn_toLp]
      with x hu hv
    change _=⟪u x,v x⟫_ℝ
    rw [hu,hv]
    simp only [RCLike.inner_apply',starRingEnd_apply,star_trivial]
  have hu : ‖u‖=‖U‖ := by
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable U),Lp.norm_def]
  have hv : ‖v‖=‖V‖ := by
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable V),Lp.norm_def]
  rw [he]
  exact (real_inner_le_norm u v).trans_eq (by rw [hu,hv])

theorem electron_pairing_integral_bound
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (V : Lp K 2 (volume : Measure Spatial.EuclideanSpace3))
    (k : Spatial.EuclideanSpace3 → ℂ) {C : ℝ} (hC : 0≤C)
    (hk : ∀ᵐ x ∂volume, ‖k x‖≤C*‖U x‖*‖V x‖) :
    ‖∫ x,k x‖≤C*‖U‖*‖V‖ := by
  have hdom : Integrable (fun x => C*(‖U x‖*‖V x‖)) :=
    ((Lp.memLp U).norm.integrable_mul (Lp.memLp V).norm).const_mul C
  calc
    _ ≤ ∫ x,C*(‖U x‖*‖V x‖) := norm_integral_le_of_norm_le hdom
      (hk.mono (fun x hx => hx.trans_eq (by ring)))
    _ = C*(∫ x,‖U x‖*‖V x‖) := integral_const_mul _ _
    _ ≤ C*(‖U‖*‖V‖) := mul_le_mul_of_nonneg_left
      (electron_integral_norm_product_le U V) hC
    _ = _ := by ring

end Spatial.Analysis
