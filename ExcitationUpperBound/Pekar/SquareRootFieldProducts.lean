import ExcitationUpperBound.Pekar.LocalizedSquareRootField

/-! The physical square-root reduced inverse absorbs the singular field
for every actual scalar H¹ electron factor. This retains the electron
factor's norm, allowing translated cutoff envelopes to be integrated. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Bosons Operators
variable {I : Type*}
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

def pekarProductSobolevOperator (χ : SobolevWeakSpace 1) : OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  (innerSL ℂ ψ).smulRight χ

theorem pekarProductSobolevOperator_value (χ : SobolevWeakSpace 1) :
    electronSobolevValueOperator (pekarProductSobolevOperator χ) ψ=
      χ.val (SobolevMultiIndex.zero 1) := by
  change ⟪ψ,ψ⟫_ℂ • χ.val (SobolevMultiIndex.zero 1)=_
  have hn : ‖ψ‖=1 := by nlinarith [pekarCenteredMinimizer_mass,norm_nonneg ψ]
  rw [inner_self_eq_norm_sq_to_K,hn]
  simp

theorem pekarProductSobolevOperator_norm (χ : SobolevWeakSpace 1) :
    ‖pekarProductSobolevOperator χ‖=‖χ‖ := by
  rw [pekarProductSobolevOperator,ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm]
  have hn : ‖ψ‖=1 := by nlinarith [pekarCenteredMinimizer_mass,norm_nonneg ψ]
  rw [hn,one_mul]

def pekarSquareRootFieldProductConstant (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  fieldSandwichSobolevConstant 1 (-dilationAmplitude (2*Real.pi)) A * ‖T‖

theorem pekarSquareRootFieldProductConstant_nonneg (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    0≤pekarSquareRootFieldProductConstant A :=
  mul_nonneg (fieldSandwichSobolevConstant_nonneg zero_le_one _ A) (norm_nonneg T)

private theorem pekarSquareRootFieldProductPart_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (χ : SobolevWeakSpace 1)
    (F : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2)
        (by norm_num) →L[ℂ] Spatial.Bosons.ElectronPhononSpace)
    (hF : ‖(electronOperatorAmplification bF (electronSobolevValueOperator T).adjoint).comp
      (F.comp (electronNumberGraphAmplification bF
        (electronSobolevValueOperator (pekarProductSobolevOperator χ))))‖≤
      fieldSandwichUniformConstant T (pekarProductSobolevOperator χ) 1
        (-dilationAmplitude (2*Real.pi)) A)
    (Γ : PhononNumberFormGraph) :
    ‖electronOperatorAmplification bF S
      (F (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num)
        (χ.val (SobolevMultiIndex.zero 1)) Γ))‖≤
      pekarSquareRootFieldProductConstant A * ‖χ‖ * ‖Γ‖ := by
  let v := weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num) ψ Γ
  let B := (electronOperatorAmplification bF (electronSobolevValueOperator T).adjoint).comp
    (F.comp (electronNumberGraphAmplification bF
      (electronSobolevValueOperator (pekarProductSobolevOperator χ))))
  have he : B v=electronOperatorAmplification bF S
      (F (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num)
        (χ.val (SobolevMultiIndex.zero 1)) Γ)) := by
    dsimp only [B]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      electronNumberGraphAmplification_tensor,pekarProductSobolevOperator_value,
      pekarReducedInverseSquareRootH1_value_adjoint]
  have hv : ‖v‖=‖Γ‖ := by
    rw [weightedSimpleTensor_norm]
    have hn : ‖ψ‖=1 := by nlinarith [pekarCenteredMinimizer_mass,norm_nonneg ψ]
    rw [hn,one_mul]
  have hB : ‖B‖≤pekarSquareRootFieldProductConstant A * ‖χ‖ := by
    exact hF.trans ((fieldSandwichUniformConstant_sobolev_bound T
      (pekarProductSobolevOperator χ) zero_le_one _ A).trans_eq
      (by rw [pekarProductSobolevOperator_norm]; rfl))
  rw [← he]
  exact (B.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hB (norm_nonneg v)).trans_eq
    (by rw [hv]))

/-- Uniform original annihilation estimate for arbitrary H¹ electron factors. -/
theorem pekarSquareRootAnnihilationProduct_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (χ : SobolevWeakSpace 1) (Γ : PhononNumberFormGraph) :
    ‖electronOperatorAmplification bF S
      (electronAnnihilationProduct A z (pekarInteractionCutoffSmearing L hL)
        (χ.val (SobolevMultiIndex.zero 1)) Γ)‖≤
      pekarSquareRootFieldProductConstant A * ‖χ‖ * ‖Γ‖ :=
  pekarSquareRootFieldProductPart_norm bF A χ _
    (transformedSmoothedAnnihilation_cutoff_norm unitConfigurationWeight
      unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
      unitConfigurationWeight_permutation A z bF T (pekarProductSobolevOperator χ)
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1) Γ

/-- Uniform original creation estimate for arbitrary H¹ electron factors. -/
theorem pekarSquareRootCreationProduct_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (χ : SobolevWeakSpace 1) (Γ : PhononNumberFormGraph) :
    ‖electronOperatorAmplification bF S
      (electronCreationProduct A z (pekarInteractionCutoffSmearing L hL)
        (χ.val (SobolevMultiIndex.zero 1)) Γ)‖≤
      pekarSquareRootFieldProductConstant A * ‖χ‖ * ‖Γ‖ :=
  pekarSquareRootFieldProductPart_norm bF A χ _
    (transformedSmoothedCreation_cutoff_norm unitConfigurationWeight
      unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
      unitConfigurationWeight_permutation A z bF T (pekarProductSobolevOperator χ)
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1) Γ

end Spatial.Analysis
