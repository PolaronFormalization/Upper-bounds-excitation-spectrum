module
public import ExcitationUpperBound.Analysis.FiniteMeasureLpEmbedding
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory.Lp
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (s : Set α)
    [IsFiniteMeasure (μ.restrict s)]

/-- Restriction to a finite-measure set, followed by the actual Hölder inclusion. -/
def finiteRestrictionToL1CLM : Lp ℂ p μ →L[ℂ] Lp ℂ 1 (μ.restrict s) :=
  (finiteMeasureToL1CLM (μ.restrict s) p hp).comp
    (LpToLpRestrictCLM α ℂ ℂ μ p s)

lemma finiteRestrictionToL1CLM_ae (f : Lp ℂ p μ) :
    finiteRestrictionToL1CLM μ p hp s f =ᵐ[μ.restrict s] f :=
  (finiteMeasureToL1CLM_ae (μ.restrict s) p hp _).trans
    (LpToLpRestrictCLM_coeFn ℂ s f)

include hp in
lemma integrableOn_of_finiteRestriction (f : Lp ℂ p μ) : IntegrableOn f s μ :=
  (L1.integrable_coeFn (finiteRestrictionToL1CLM μ p hp s f)).congr
    (finiteRestrictionToL1CLM_ae μ p hp s f)

lemma integral_norm_finiteRestriction_le (f : Lp ℂ p μ) :
    (∫ x in s, ‖f x‖ ∂μ) ≤ ‖finiteRestrictionToL1CLM μ p hp s‖ * ‖f‖ := by
  calc
    (∫ x in s, ‖f x‖ ∂μ) = ‖finiteRestrictionToL1CLM μ p hp s f‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((finiteRestrictionToL1CLM_ae μ p hp s f).fun_comp norm).symm
    _ ≤ _ := (finiteRestrictionToL1CLM μ p hp s).le_opNorm f

/-- The set integral as a bounded functional on the original `Lᵖ` space. -/
def finiteSetIntegralCLM : Lp ℂ p μ →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (finiteRestrictionToL1CLM μ p hp s)

lemma finiteSetIntegralCLM_apply (f : Lp ℂ p μ) :
    finiteSetIntegralCLM μ p hp s f = ∫ x in s, f x ∂μ := by
  change L1.integralCLM' ℂ (finiteRestrictionToL1CLM μ p hp s f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (finiteRestrictionToL1CLM_ae μ p hp s f)

end MeasureTheory.Lp
