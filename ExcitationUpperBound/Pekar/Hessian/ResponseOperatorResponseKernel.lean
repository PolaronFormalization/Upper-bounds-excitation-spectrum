import ExcitationUpperBound.Pekar.Hessian.HessianRieszInjectivity

/-! The first exact injectivity reduction for the response operator K:
vanishing K-energy forces the actual reduced electron response to vanish. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem responseOperator_zero_response
    (η : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3))
    (hK : responseOperator η = 0) : electronResponse η = 0 := by
  have hm := electronResponse_mem η
  have hd := responseOperator_diagonal η
  rw [hK, inner_zero_right] at hd
  obtain ⟨c, C, hc, hC, hco⟩ := exists_pekarElectronForm_h1_equivalence
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
    pekarHessianRealProfile_ae
  have hb := (hco (electronResponse η)
    ((mem_pekarElectronOrthogonal pekarCenteredMinimizer _).mp hm)).1
  rw [← hd] at hb
  have hprod : c * ‖electronResponse η‖ ^ 2 = 0 := by
    exact le_antisymm hb (mul_nonneg hc.le (sq_nonneg _))
  have hnorm : ‖electronResponse η‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hc.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end Spatial.Analysis
