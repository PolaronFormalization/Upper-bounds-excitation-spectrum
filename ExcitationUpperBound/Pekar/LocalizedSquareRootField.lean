import ExcitationUpperBound.Pekar.Field.FieldCorrectionParts
import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoffCommutator
import ExcitationUpperBound.Fock.NumberDampedElectronField
import ExcitationUpperBound.Trial.Electron.ElectronTranslationDerivatives
import ExcitationUpperBound.Energy.Correction.CorrectionFormInput

/-! Uniform bounds for the literal translated field followed by
√R u_R E_y. Both ordinary field parts are retained separately, so that
their number-damping preimages have the same ultraviolet bound. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Bosons Operators
variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem electronOperatorAmplification_positive_translation
    (b : HilbertBasis I ℂ H) (y : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronOperatorAmplification b (lpTranslation 2 (-y)).toContinuousLinearMap F=
      electronTranslationL2 y F := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  rw [electronOperatorAmplification_coordinates,electronTranslationL2_coordinates]
  rfl

local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "Pψ" => sobolevRankOneProjector pekarCenteredMinimizer

/-- The H¹ operator E_{−y}u_R√R whose adjoint is the physical left sandwich. -/
def pekarTranslatedCutoffSquareRootSobolev (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  (sobolevTranslation 1 y).toContinuousLinearMap.comp
    ((sobolevCutoffOperator 1 R hR).comp T)

/-- Literal √R u_R E_y on the original scalar electron L² carrier. -/
def pekarLocalizedSquareRootOperator (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    OnePhonon →L[ℂ] OnePhonon :=
  (S).comp ((spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).comp
    (lpTranslation 2 (-y)).toContinuousLinearMap)

theorem pekarTranslatedCutoffSquareRootSobolev_value
    (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) (u : OnePhonon) :
    electronSobolevValueOperator (pekarTranslatedCutoffSquareRootSobolev R hR y) u=
      lpTranslation 2 y
        (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR (S u)) := by
  change (sobolevTranslation 1 y ((sobolevCutoffOperator 1 R hR) (T u))).val
    (SobolevMultiIndex.zero 1)=_
  rw [sobolevTranslation_zeroth,sobolevCutoffOperator_apply,sobolevCutoff_zeroth,
    pekarReducedInverseSquareRootH1_zeroth_apply,spatialCutoffDerivativeMultiplier_zero]

theorem pekarTranslatedCutoffSquareRootSobolev_adjoint
    (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    (electronSobolevValueOperator (pekarTranslatedCutoffSquareRootSobolev R hR y)).adjoint=
      pekarLocalizedSquareRootOperator R hR y := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,
    pekarTranslatedCutoffSquareRootSobolev_value]
  have ht := lpTranslation_two_inner (-y)
    (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR (S f)) g
  rw [neg_neg] at ht
  rw [← ht,spatialCutoffMultiplier_symmetric]
  exact pekarReducedInverseSquareRoot_isPositive pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
    pekarHessianRealProfile_ae |>.isSymmetric f _

theorem pekarLocalizedSquareRootOperator_amplification
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) (F : Spatial.Bosons.ElectronPhononSpace) :
    electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y) F=
      electronOperatorAmplification bF S
        (electronOperatorAmplification bF
          (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
          (electronTranslationL2 y F)) := by
  rw [pekarLocalizedSquareRootOperator,electronOperatorAmplification_comp,
    electronOperatorAmplification_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,electronOperatorAmplification_positive_translation]

theorem pekarTranslatedCutoffSquareRootSobolev_norm
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslatedCutoffSquareRootSobolev R hR y‖≤sobolevCutoffUniformConstant 1 * ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sobolevCutoffUniformConstant_nonneg 1) (norm_nonneg T))
  intro u
  change ‖sobolevTranslation 1 y ((sobolevCutoffOperator 1 R hR) (T u))‖≤_
  rw [LinearIsometry.norm_map]
  exact ((sobolevCutoffOperator 1 R hR).le_opNorm (T u)).trans
    ((mul_le_mul (sobolevCutoffOperator_uniform_norm 1 R hR hR1)
      ((T).le_opNorm u) (norm_nonneg _) (sobolevCutoffUniformConstant_nonneg 1)).trans_eq
      (by ring))

def pekarLocalizedSquareRootFieldConstant (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  fieldSandwichSobolevConstant 1 (-dilationAmplitude (2*Real.pi)) A *
    sobolevCutoffUniformConstant 1 * ‖T‖ * ‖Pψ‖

theorem pekarLocalizedSquareRootFieldConstant_nonneg (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) :
    0≤pekarLocalizedSquareRootFieldConstant A := by
  unfold pekarLocalizedSquareRootFieldConstant
  positivity [fieldSandwichSobolevConstant_nonneg zero_le_one (-dilationAmplitude (2*Real.pi)) A,
    sobolevCutoffUniformConstant_nonneg 1]

private theorem pekarLocalizedSquareRootFieldPart_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y : Spatial.EuclideanSpace3)
    (F : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2)
        (by norm_num) →L[ℂ] Spatial.Bosons.ElectronPhononSpace)
    (hF : ‖(electronOperatorAmplification bF
        (electronSobolevValueOperator (pekarTranslatedCutoffSquareRootSobolev R hR y)).adjoint).comp
      (F.comp (electronNumberGraphAmplification bF (electronSobolevValueOperator Pψ)))‖≤
      fieldSandwichUniformConstant (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ 1
        (-dilationAmplitude (2*Real.pi)) A)
    (Γ : PhononNumberFormGraph) :
    ‖electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
      (F (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ))‖≤
      pekarLocalizedSquareRootFieldConstant A * ‖Γ‖ := by
  let v := weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ
  let B := (electronOperatorAmplification bF
      (electronSobolevValueOperator (pekarTranslatedCutoffSquareRootSobolev R hR y)).adjoint).comp
    (F.comp (electronNumberGraphAmplification bF (electronSobolevValueOperator Pψ)))
  have hv : ‖v‖=‖Γ‖ := by
    rw [weightedSimpleTensor_norm]
    have hn : ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖=1 := by
      nlinarith [pekarCenteredMinimizer_mass,
        norm_nonneg (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))]
    rw [hn,one_mul]
  have he : B v=electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y) (F v) := by
    dsimp only [B]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      electronNumberGraphAmplification_groundTensor bF pekarCenteredMinimizer pekarCenteredMinimizer_mass,
      pekarTranslatedCutoffSquareRootSobolev_adjoint]
  rw [← he]
  have hbound : ‖B‖≤pekarLocalizedSquareRootFieldConstant A := by
    calc
      _ ≤ fieldSandwichUniformConstant (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ 1
          (-dilationAmplitude (2*Real.pi)) A := hF
      _ ≤ fieldSandwichSobolevConstant 1 (-dilationAmplitude (2*Real.pi)) A *
          ‖pekarTranslatedCutoffSquareRootSobolev R hR y‖ * ‖Pψ‖ :=
        fieldSandwichUniformConstant_sobolev_bound _ _ zero_le_one _ A
      _ ≤ fieldSandwichSobolevConstant 1 (-dilationAmplitude (2*Real.pi)) A *
          (sobolevCutoffUniformConstant 1 * ‖T‖) * ‖Pψ‖ := by
        gcongr
        · exact fieldSandwichSobolevConstant_nonneg zero_le_one _ A
        · exact pekarTranslatedCutoffSquareRootSobolev_norm R hR hR1 y
      _ = _ := by unfold pekarLocalizedSquareRootFieldConstant; ring
  exact (B.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hbound
    (norm_nonneg v)).trans_eq (by rw [hv]))

theorem pekarLocalizedSquareRootAnnihilation_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y z : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (Γ : PhononNumberFormGraph) :
    ‖electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
      (electronAnnihilationProduct A z (pekarInteractionCutoffSmearing L hL)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ)‖≤
      pekarLocalizedSquareRootFieldConstant A * ‖Γ‖ :=
  pekarLocalizedSquareRootFieldPart_norm bF A R hR hR1 y _
    (transformedSmoothedAnnihilation_cutoff_norm unitConfigurationWeight
      unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
      unitConfigurationWeight_permutation A z bF
      (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1) Γ

theorem pekarLocalizedSquareRootCreation_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y z : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (Γ : PhononNumberFormGraph) :
    ‖electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
      (electronCreationProduct A z (pekarInteractionCutoffSmearing L hL)
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ)‖≤
      pekarLocalizedSquareRootFieldConstant A * ‖Γ‖ :=
  pekarLocalizedSquareRootFieldPart_norm bF A R hR hR1 y _
    (transformedSmoothedCreation_cutoff_norm unitConfigurationWeight
      unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
      unitConfigurationWeight_permutation A z bF
      (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1) Γ

end Spatial.Analysis
