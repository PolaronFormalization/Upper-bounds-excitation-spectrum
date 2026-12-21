import StrongCoupling.Spatial.Analysis.L2Quotient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Born density of an ACTUAL L2 vector, allowing the electron Hilbert space
as the coefficient space. -/
def l2DensityMeasure (μ : Measure X) (v : Lp E 2 μ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (‖v x‖^2))

theorem l2DensityMeasure_univ (μ : Measure X) (v : Lp E 2 μ) :
    l2DensityMeasure μ v univ = ENNReal.ofReal (‖v‖^2) := by
  have hi := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ (fun x => sq_nonneg ‖v x‖))
  unfold l2DensityMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← he,← l2_norm_sq (𝕜 := ℂ) v]

instance (μ : Measure X) (v : Lp E 2 μ) : IsFiniteMeasure (l2DensityMeasure μ v) where
  measure_univ_lt_top := by rw [l2DensityMeasure_univ]; exact ENNReal.ofReal_lt_top

theorem l2DensityMeasure_mass (μ : Measure X) (v : Lp E 2 μ) :
    (l2DensityMeasure μ v).real univ = ‖v‖^2 := by
  rw [Measure.real,l2DensityMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem l2DensityMeasure_zero (μ : Measure X) : l2DensityMeasure μ (0 : Lp E 2 μ) = 0 := by
  apply Measure.ext
  intro s hs
  change l2DensityMeasure μ (0 : Lp E 2 μ) s = 0
  apply le_antisymm _ (by positivity)
  calc
    _ ≤ l2DensityMeasure μ (0 : Lp E 2 μ) univ := measure_mono (subset_univ s)
    _ = 0 := by rw [l2DensityMeasure_univ,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]

theorem integral_l2DensityMeasure (μ : Measure X) (v : Lp E 2 μ) (f : X → ℝ) :
    (∫ x, f x ∂l2DensityMeasure μ v) = ∫ x, ‖v x‖^2*f x ∂μ := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖v x‖^2)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2)
  have he := integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top)) f
  simpa only [l2DensityMeasure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] using he

end Spatial.Analysis
