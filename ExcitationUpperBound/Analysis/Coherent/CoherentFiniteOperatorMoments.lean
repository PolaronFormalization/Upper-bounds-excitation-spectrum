import StrongCoupling.Spatial.Coherent.CoherentMomentTransport

/-! The verified bounded-operator first moment specialized to genuinely
finite coherent coefficients, as required for the projected interaction. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def finiteCoherentOccupationVector {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) : lp (fun _ : Fin d → ℕ => E) 2 :=
  ∑ h ∈ F, lp.single (E := fun _ : Fin d → ℕ => E) 2 h (v h)

private theorem finiteCoherentOccupationVector_apply {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (h : Fin d → ℕ) :
    finiteCoherentOccupationVector F v h = if h ∈ F then v h else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteCoherentOccupationVector]
  | @insert i F hi ih =>
    simp only [finiteCoherentOccupationVector,Finset.sum_insert hi] at ⊢
    change (lp.single (E := fun _ : Fin d → ℕ => E) 2 i (v i)) h + finiteCoherentOccupationVector F v h = _
    rw [ih,lp.single_apply]
    by_cases hh : h = i
    · subst h
      simp [hi]
    · by_cases hF : h ∈ F <;> simp [hh,hF,eq_comm]


private theorem finiteCoherentOccupationVector_evaluation {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (w : Fin d → ℂ) :
    coherentOccupationEvaluation w (finiteCoherentOccupationVector F v) = finiteCoherentExpansion F v w := by
  classical
  unfold coherentOccupationEvaluation finiteCoherentExpansion
  rw [tsum_eq_sum (s := F) (fun h hh => by
    rw [finiteCoherentOccupationVector_apply,if_neg hh,smul_zero])]
  apply Finset.sum_congr rfl
  intro h hh
  rw [finiteCoherentOccupationVector_apply,if_pos hh]

/-- Exact finite bounded residual-operator first moment, with integrability,
using the established alpha scaling and the unchanged inner-product convention. -/
theorem finiteCoherentExpansion_operator_first_moment_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E)
    (j : Fin d) (A : E →L[ℂ] E) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪finiteCoherentExpansion F v (α • z),A (finiteCoherentExpansion F v (α • z))⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪finiteCoherentExpansion F v (α • z),A (finiteCoherentExpansion F v (α • z))⟫_ℂ) =
      (α:ℂ)⁻¹ * ∑ r ∈ F, if Function.update r j (r j+1) ∈ F then
        (Real.sqrt (r j+1:ℕ):ℂ)*⟪v r,A (v (Function.update r j (r j+1)))⟫_ℂ else 0 := by
  classical
  let U := finiteCoherentOccupationVector F v
  have hu : Summable (fun h : Fin d → ℕ => ((∑ k, h k):ℝ)*‖U h‖^2) := by
    apply (hasSum_sum_of_ne_finset_zero (s := F) ?_).summable
    intro h hh
    change ((∑ k, h k):ℝ)*‖finiteCoherentOccupationVector F v h‖^2 = 0
    rw [finiteCoherentOccupationVector_apply,if_neg hh,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  have he := coherentOccupationEvaluation_residual_first_moment_scaled j α hα A U hu
  simp_rw [show U = finiteCoherentOccupationVector F v from rfl,finiteCoherentOccupationVector_evaluation] at he
  refine ⟨he.1,he.2.trans ?_⟩
  congr 1
  calc
    _ = ∑ r ∈ F, (Real.sqrt (r j+1:ℕ):ℂ)*
        ⟪finiteCoherentOccupationVector F v r,A (finiteCoherentOccupationVector F v (Function.update r j (r j+1)))⟫_ℂ := by
      apply tsum_eq_sum
      intro r hr
      rw [finiteCoherentOccupationVector_apply,if_neg hr,inner_zero_left,mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [finiteCoherentOccupationVector_apply,if_pos hr,finiteCoherentOccupationVector_apply]
      by_cases hh : Function.update r j (r j+1) ∈ F
      · simp only [if_pos hh]
      · simp only [if_neg hh,map_zero,inner_zero_right,mul_zero]

end Spatial.Analysis
