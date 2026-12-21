import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorGroundSource

/-! The next exact injectivity reduction: a vector in the kernel of K has
forcing only in the one-dimensional electron ground-state direction. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem responseOperator_zero_forcing_ground
    (η : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3))
    (hK : responseOperator η = 0) :
    ∃ c : ℂ, responseOperatorForcing η =
      c • pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) := by
  let ψ := pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
  let f := responseOperatorForcing η
  let c : ℂ := ⟪ψ, f⟫_ℂ
  have hunit : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hn : ‖ψ‖ = 1 := by
      nlinarith [pekarCenteredMinimizer_mass, norm_nonneg ψ]
    rw [hn]
    norm_num
  have horth : f - c • ψ ∈ pekarElectronL2Orthogonal pekarCenteredMinimizer := by
    apply (mem_pekarElectronL2Orthogonal pekarCenteredMinimizer _).mpr
    apply (inner_eq_zero_symm).mp
    change ⟪ψ, f - c • ψ⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hunit, mul_one]
    exact sub_self c
  let R := pekarReducedInverseL2 pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
    pekarHessianRealProfile_ae
  have hRf : R f = 0 := by
    change (electronResponse η).val (SobolevMultiIndex.zero 1) = 0
    rw [responseOperator_zero_response η hK]
    rfl
  have hRψ : R ψ = 0 := pekarChosenReducedInverse_ground_zero
  have hRsub : R (f - c • ψ) = 0 := by
    rw [map_sub, map_smul, hRf, hRψ, smul_zero, sub_zero]
  have hz := pekarReducedInverseL2_eq_zero pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae (f - c • ψ) horth hRsub
  exact ⟨c, sub_eq_zero.mp hz⟩

end Spatial.Analysis
