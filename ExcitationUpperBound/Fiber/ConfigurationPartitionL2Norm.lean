import StrongCoupling.Spatial.Analysis.L2Quotient
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact partition of L2 norms for the ACTUAL vector-valued representatives.
No probability or finite-volume assumption is used. -/
theorem l2_real_partition_norm_sq (μ : Measure X) (a b : X → ℝ)
    (u v w : Lp E 2 μ) (hpart : ∀ᵐ x ∂μ, (a x)^2+(b x)^2=1)
    (hv : ∀ᵐ x ∂μ, v x=(a x:ℂ) • u x)
    (hw : ∀ᵐ x ∂μ, w x=(b x:ℂ) • u x) :
    ‖v‖^2+‖w‖^2=‖u‖^2 := by
  have hiv : Integrable (fun x => ‖v x‖^2) μ := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hiw : Integrable (fun x => ‖w x‖^2) μ := (Lp.memLp w).integrable_norm_pow (p := 2) (by norm_num)
  rw [l2_norm_sq (𝕜 := ℂ) v,l2_norm_sq (𝕜 := ℂ) w,l2_norm_sq (𝕜 := ℂ) u,←integral_add hiv hiw]
  apply integral_congr_ae
  filter_upwards [hpart,hv,hw] with x hp hv hw
  rw [hv,hw]
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←add_mul,hp,one_mul]

end Spatial.Analysis
