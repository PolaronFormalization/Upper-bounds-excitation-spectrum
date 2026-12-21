import StrongCoupling.Spatial.Analysis.L2Domination
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Uniformly bounded real-linear operator fields act on actual complex L²
classes. AE operator-norm convergence and strong vector convergence imply
strong product convergence. This is a prerequisite, not a Sobolev chain rule. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma memLp_operatorField_apply (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (v : Lp ℂ 2 μ) :
    MemLp (fun x => A x (v x)) 2 μ := by
  apply (Lp.memLp v).of_le_mul
    ((ContinuousLinearMap.apply ℝ ℂ).flip.aestronglyMeasurable_comp₂ hA (Lp.aestronglyMeasurable v))
  filter_upwards [hC] with x hx
  exact ((A x).le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Actual product class, without an additional carrier or analytic packet. -/
def l2OperatorFieldApply (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_operatorField_apply A hA C hC v).toLp (fun x => A x (v x))

lemma l2OperatorFieldApply_ae (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (v : Lp ℂ 2 μ) :
    l2OperatorFieldApply A hA C hC v =ᵐ[μ] fun x => A x (v x) :=
  MemLp.coeFn_toLp _

lemma norm_l2OperatorFieldApply_sub_le (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (u v : Lp ℂ 2 μ) :
    ‖l2OperatorFieldApply A hA C hC u - l2OperatorFieldApply A hA C hC v‖ ≤
      (C : ℝ) * ‖u - v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [l2OperatorFieldApply_ae A hA C hC u,
    l2OperatorFieldApply_ae A hA C hC v,
    Lp.coeFn_sub (l2OperatorFieldApply A hA C hC u) (l2OperatorFieldApply A hA C hC v),
    Lp.coeFn_sub u v, hC] with x hu hv hs hd hx
  simp only [Pi.sub_apply] at hs hd
  rw [hs, hu, hv, hd, ← map_sub]
  exact ((A x).le_opNorm (u x - v x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- DCT applies to a fixed vector field; the dominating function is C times
its canonical representative norm, whose square is genuinely integrable. -/
theorem tendsto_l2OperatorFieldApply_fixed
    (Aₙ : ℕ → X → ℂ →L[ℝ] ℂ) (A : X → ℂ →L[ℝ] ℂ)
    (hAₙ : ∀ n, AEStronglyMeasurable (Aₙ n) μ) (hA : AEStronglyMeasurable A μ)
    (C : ℝ≥0) (hCₙ : ∀ n, ∀ᵐ x ∂μ, ‖Aₙ n x‖ ≤ C)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Aₙ n x) atTop (𝓝 (A x)))
    (v : Lp ℂ 2 μ) :
    Tendsto (fun n => l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n) v) atTop
      (𝓝 (l2OperatorFieldApply A hA C hC v)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => Aₙ n x (v x)) μ :=
    (memLp_operatorField_apply (Aₙ n) (hAₙ n) C (hCₙ n) v).aestronglyMeasurable
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => Aₙ n x (v x)) atTop (𝓝 (A x (v x))) := by
    filter_upwards [hlim] with x hx
    exact ((ContinuousLinearMap.apply ℝ ℂ (v x)).continuous.tendsto (A x)).comp hx
  have hg : Measurable (fun x => (C : ℝ) * ‖v x‖) :=
    measurable_const.mul (Lp.stronglyMeasurable v).norm.measurable
  have hi : Integrable (fun x => ((C : ℝ) * ‖v x‖)^2) μ := by
    have hv : Integrable (fun x => ‖v x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    simpa only [mul_pow] using hv.const_mul ((C : ℝ)^2)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖Aₙ n x (v x)‖ ≤ (C : ℝ) * ‖v x‖ := by
    filter_upwards [hCₙ n] with x hx
    exact ((Aₙ n x).le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  obtain ⟨hs, hf, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi hb
  have he (n : ℕ) : (hs n).toLp (fun x => Aₙ n x (v x)) =
      l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n) v := by
    apply Lp.ext
    exact (hs n).coeFn_toLp.trans (l2OperatorFieldApply_ae _ _ _ _ _).symm
  have he' : hf.toLp (fun x => A x (v x)) = l2OperatorFieldApply A hA C hC v := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans (l2OperatorFieldApply_ae _ _ _ _ _).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, he'] using ht

/-- Strong actual L² product convergence for simultaneously varying bounded
real-linear operator fields and strongly convergent actual L² vectors. -/
theorem tendsto_l2OperatorFieldApply
    (Aₙ : ℕ → X → ℂ →L[ℝ] ℂ) (A : X → ℂ →L[ℝ] ℂ)
    (hAₙ : ∀ n, AEStronglyMeasurable (Aₙ n) μ) (hA : AEStronglyMeasurable A μ)
    (C : ℝ≥0) (hCₙ : ∀ n, ∀ᵐ x ∂μ, ‖Aₙ n x‖ ≤ C)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Aₙ n x) atTop (𝓝 (A x)))
    (vₙ : ℕ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    (hv : Tendsto vₙ atTop (𝓝 v)) :
    Tendsto (fun n => l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n) (vₙ n)) atTop
      (𝓝 (l2OperatorFieldApply A hA C hC v)) := by
  have hfixed := tendsto_l2OperatorFieldApply_fixed Aₙ A hAₙ hA C hCₙ hC hlim v
  have hcap : Tendsto (fun n => (C : ℝ) * ‖vₙ n - v‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul (C : ℝ)
  have hmove : Tendsto (fun n => ‖l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n) (vₙ n) -
      l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n) v‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      norm_l2OperatorFieldApply_sub_le (Aₙ n) (hAₙ n) C (hCₙ n) (vₙ n) v) hcap
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_sub_le_norm_sub_add_norm_sub _
      (l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n) v) _) _
  simpa only [zero_add] using hmove.add (tendsto_iff_norm_sub_tendsto_zero.mp hfixed)

end Spatial.Analysis
