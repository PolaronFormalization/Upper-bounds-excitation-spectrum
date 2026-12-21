import ExcitationUpperBound.Pekar.Hessian.HessianUniformConvolutionBound
import StrongCoupling.Spatial.Analysis.Shear

/-! Extended nonnegative Tonelli bound for the concrete Hessian kernel.
This proof does not use the unchecked Bochner kernel-energy drafts. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

theorem exists_hessianKernel_lintegral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ z : E × E, f (z.1 - z.2) *
        ENNReal.ofReal (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))
        ∂((volume : Measure E).prod (volume : Measure E))) ≤
      ENNReal.ofReal C * ∫⁻ x : E, f x := by
  obtain ⟨C, hC, hK⟩ := exists_hessian_uniform_convolution_bound
  refine ⟨C, hC, ?_⟩
  intro f hf
  let W : E × E → ℝ := fun z => 1 / ((1 + ‖z.2 + z.1‖ ^ 2) * ‖z.2‖ ^ 2)
  let G : E × E → ℝ≥0∞ := fun z => f z.1 * ENNReal.ofReal (W z)
  have hW : Measurable W := by dsimp only [W]; fun_prop
  have hG : Measurable G := by
    change Measurable ((f ∘ Prod.fst) * (fun z : E × E => ENNReal.ofReal (W z)))
    exact (hf.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp hW)
  have hrow (r : E) : (∫⁻ q : E, ENNReal.ofReal (W (r, q))) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hK r).1
      (Eventually.of_forall (fun q : E => by change 0 ≤ 1 / ((1 + ‖q + r‖ ^ 2) * ‖q‖ ^ 2); positivity))]
    exact ENNReal.ofReal_le_ofReal (hK r).2
  have hbound : (∫⁻ z : E × E, G z
      ∂((volume : Measure E).prod (volume : Measure E))) ≤ ENNReal.ofReal C * ∫⁻ x : E, f x := by
    rw [lintegral_prod G hG.aemeasurable]
    calc
      _ = ∫⁻ r : E, f r * ∫⁻ q : E, ENNReal.ofReal (W (r, q)) := by
        apply lintegral_congr
        intro r
        exact lintegral_const_mul (f r)
          (ENNReal.measurable_ofReal.comp (hW.comp measurable_prodMk_left))
      _ ≤ ∫⁻ r : E, f r * ENNReal.ofReal C :=
        lintegral_mono (fun r => mul_le_mul' le_rfl (hrow r))
      _ = _ := by
        rw [lintegral_mul_const _ hf]
        exact mul_comm _ _
  let S := productShear (fun q : E => -q) measurable_neg
  have hs := productShear_lintegral (volume : Measure E) (fun q : E => -q) measurable_neg G hG
  have heq : (fun z : E × E => G (S z)) =
      (fun z => f (z.1 - z.2) * ENNReal.ofReal
        (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))) := by
    funext z
    change f (z.1 + -z.2) * ENNReal.ofReal
      (1 / ((1 + ‖z.2 + (z.1 + -z.2)‖ ^ 2) * ‖z.2‖ ^ 2)) = _
    rw [show z.2 + (z.1 + -z.2) = z.1 by abel]
    simp only [sub_eq_add_neg]
  rw [heq] at hs
  exact hs.trans_le hbound

end Spatial.Analysis
