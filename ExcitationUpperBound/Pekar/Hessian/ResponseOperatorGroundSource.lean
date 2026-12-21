import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorResponseKernel
import ExcitationUpperBound.Pekar.Electron.ReducedElectronInjectivity

/-! The exact ground-state source is killed by the reduced inverse,
since its range lies in the original complex-orthogonal electron space. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekarChosenReducedInverse_ground_zero :
    pekarReducedInverseL2 pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile
      pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
      pekarHessianRealProfile_ae
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) = 0 := by
  let ψ := pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
  let h := pekarReducedInverseH1 pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
    pekarHessianRealProfile_ae ψ
  have hm : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer :=
    pekarReducedInverseH1_mem pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile
      pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
      pekarHessianRealProfile_ae ψ
  have ho := (mem_pekarElectronOrthogonal pekarCenteredMinimizer h).mp hm
  have hp := pekarReducedInverseL2_self_pairing pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae ψ
  have hf : pekarElectronForm pekarCenteredMinimizer h = 0 := by
    change ⟪h.val (SobolevMultiIndex.zero 1), ψ⟫_ℂ =
      (pekarElectronForm pekarCenteredMinimizer h : ℂ) at hp
    rw [ho] at hp
    exact_mod_cast hp.symm
  obtain ⟨c, C, hc, hC, hco⟩ := exists_pekarElectronForm_h1_equivalence
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
  have hb := (hco h ((mem_pekarElectronOrthogonal pekarCenteredMinimizer h).mp hm)).1
  rw [hf] at hb
  have hprod : c * ‖h‖ ^ 2 = 0 := le_antisymm hb (mul_nonneg hc.le (sq_nonneg _))
  have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hprod).resolve_left hc.ne'))
  change h.val (SobolevMultiIndex.zero 1) = 0
  rw [hz]
  rfl

end Spatial.Analysis
