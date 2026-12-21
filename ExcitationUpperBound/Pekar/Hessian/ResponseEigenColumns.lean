import ExcitationUpperBound.Pekar.Hessian.ResponseComplexGram
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Actual source response columns Te_j, in the original orthogonal H1 domain. -/
def responseColumn (i : Fin 3 ⊕ ℕ) : pekarElectronOrthogonal pekarCenteredMinimizer :=
  ⟨electronResponse (pekarHessianRealBasis i),
    electronResponse_mem (pekarHessianRealBasis i)⟩

/-- Exact complex energy orthogonality of the actual original response columns. -/
theorem responseColumn_gram (i j : Fin 3 ⊕ ℕ) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
      (responseColumn i).val (responseColumn j).val=
      if i=j then (responseEigenvalueWeight j:ℂ) else 0 := by
  change pekarElectronSesq _ _ _ (electronResponse (pekarHessianRealBasis i))
    (electronResponse (pekarHessianRealBasis j))=_
  rw [electronResponse_complex_gram,responseOperator_realBasis,inner_smul_right]
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K,pekarHessianRealBasis.orthonormal.norm_eq_one]
    norm_num
  · rw [if_neg hij,pekarHessianRealBasis.orthonormal.inner_eq_zero hij,mul_zero,Complex.ofReal_zero]

lemma responseEigenvalueWeight_pos (i : Fin 3 ⊕ ℕ) : 0 < responseEigenvalueWeight i := by
  rcases i with j|n
  · exact zero_lt_one
  · exact internalResponseEigenvalue_pos n

end Spatial.Analysis
