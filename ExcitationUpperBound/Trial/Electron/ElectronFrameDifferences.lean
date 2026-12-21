import ExcitationUpperBound.Energy.Correction.CorrectionElectronKernel

/-! Differences of the literal centered electron form under two bounded
residual frames. These identities retain all four Sobolev components. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]
local notation "Vψ" => pekarPotentialCLM pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy

theorem electronBochnerMap_sub
    (A B : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) (F : Spatial.Bosons.ElectronPhononSpace) :
    (A-B).compLpL 2 volume F=A.compLpL 2 volume F-B.compLpL 2 volume F := by
  apply Lp.ext
  filter_upwards [(A-B).coeFn_compLpL F,A.coeFn_compLpL F,B.coeFn_compLpL F,
    Lp.coeFn_sub (A.compLpL 2 volume F) (B.compLpL 2 volume F)] with x hab ha hb hs
  rw [hab,hs,Pi.sub_apply,ha,hb]
  rfl

theorem pekarElectronFrameCoefficient_sub (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A B : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (G K : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    pekarElectronFrameCoefficient bF (A-B) G K=
      pekarElectronFrameCoefficient bF A G K-pekarElectronFrameCoefficient bF B G K := by
  dsimp only [pekarElectronFrameCoefficient,pekarElectronVectorSesq,residualElectronSobolevMap]
  simp only [electronBochnerMap_sub,inner_sub_right,Finset.sum_sub_distrib]
  ring

theorem pekarElectronFrameDifference_bound (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A B : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (G K : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) {H : ℝ}
    (hcoord : ∀ β : SobolevMultiIndex 1,
      ‖⟪G.val β,A.compLpL 2 volume (K.val β)⟫_ℂ-⟪G.val β,B.compLpL 2 volume (K.val β)⟫_ℂ‖≤H)
    (hpotential :
      ‖⟪electronOperatorAmplification bF Vψ (G.val (SobolevMultiIndex.zero 1)),
          A.compLpL 2 volume (K.val (SobolevMultiIndex.zero 1))⟫_ℂ-
        ⟪electronOperatorAmplification bF Vψ (G.val (SobolevMultiIndex.zero 1)),
          B.compLpL 2 volume (K.val (SobolevMultiIndex.zero 1))⟫_ℂ‖≤‖Vψ‖*H) :
    ‖pekarElectronFrameCoefficient bF A G K-pekarElectronFrameCoefficient bF B G K‖≤
      pekarCenteredElectronFormBound*H := by
  rw [← pekarElectronFrameCoefficient_sub]
  have h := pekarElectronFrameCoefficient_error_bound bF (A-B) G K 0 (H := H)
  simp only [electronBochnerMap_sub,inner_sub_right,zero_mul,sub_zero] at h
  exact h hcoord hpotential

end Spatial
