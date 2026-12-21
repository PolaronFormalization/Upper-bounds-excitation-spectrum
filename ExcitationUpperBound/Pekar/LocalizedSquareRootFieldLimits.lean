import ExcitationUpperBound.Pekar.LocalizedSquareRootField

/-! The original localized translated square-root field: a literal cutoff
section, its ultraviolet comparison and its explicit number-damping preimage. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial.Analysis
open Bosons Operators
variable {I : Type*}
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "Pψ" => sobolevRankOneProjector pekarCenteredMinimizer
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

def pekarLocalizedSquareRootField
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberFormGraph) : Spatial.Bosons.ElectronPhononSpace :=
  electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
    (electronAnnihilationProduct A z (pekarInteractionCutoffSmearing L hL) ψ Γ+
      electronCreationProduct A z (pekarInteractionCutoffSmearing L hL) ψ Γ)

theorem pekarLocalizedSquareRootField_eq_sandwich
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberFormGraph) :
    pekarLocalizedSquareRootField bF A R hR y z L hL Γ=
      cutoffFieldSandwich unitConfigurationWeight unitConfigurationWeight_measurable
        zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation
        A z bF (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ
        (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩
        (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num) ψ Γ) := by
  simp only [cutoffFieldSandwich,transformedSmoothedField,ContinuousLinearMap.add_apply,
    transformedSmoothedAnnihilation,transformedSmoothedCreation,
    ContinuousLinearMap.comp_apply,
    electronNumberGraphAmplification_groundTensor bF pekarCenteredMinimizer pekarCenteredMinimizer_mass,
    pekarTranslatedCutoffSquareRootSobolev_adjoint]
  exact map_add (electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)) _ _

theorem pekarLocalizedSquareRootField_uniform_constant
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y : Spatial.EuclideanSpace3) :
    fieldSandwichUniformConstant (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ 1
      (-dilationAmplitude (2*Real.pi)) A≤pekarLocalizedSquareRootFieldConstant A := by
  apply (fieldSandwichUniformConstant_sobolev_bound _ _ zero_le_one _ A).trans
  unfold pekarLocalizedSquareRootFieldConstant
  calc
    _ ≤ fieldSandwichSobolevConstant 1 (-dilationAmplitude (2*Real.pi)) A *
        (sobolevCutoffUniformConstant 1 * ‖T‖) * ‖Pψ‖ := by
      gcongr
      · exact fieldSandwichSobolevConstant_nonneg zero_le_one _ A
      · exact pekarTranslatedCutoffSquareRootSobolev_norm R hR hR1 y
    _ = _ := by ring

private theorem groundTensor_norm (Γ : PhononNumberFormGraph) :
    ‖weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num) ψ Γ‖=‖Γ‖ := by
  rw [weightedSimpleTensor_norm]
  have hn : ‖ψ‖=1 := by nlinarith [pekarCenteredMinimizer_mass,norm_nonneg ψ]
  rw [hn,one_mul]

theorem pekarLocalizedSquareRootField_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y z : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (Γ : PhononNumberFormGraph) :
    ‖pekarLocalizedSquareRootField bF A R hR y z L hL Γ‖≤
      pekarLocalizedSquareRootFieldConstant A * ‖Γ‖ := by
  rw [pekarLocalizedSquareRootField_eq_sandwich]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [groundTensor_norm]
  exact mul_le_mul_of_nonneg_right
    ((cutoffFieldSandwich_uniform_norm unitConfigurationWeight unitConfigurationWeight_measurable
      zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation A z bF
      (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ
      (-dilationAmplitude (2*Real.pi)) ⟨L,hL⟩ hL1).trans
      (pekarLocalizedSquareRootField_uniform_constant A R hR hR1 y)) (norm_nonneg Γ)

/-- Actual ultraviolet cutoff error, uniform in both translated electron centers. -/
theorem pekarLocalizedSquareRootField_cutoff_difference
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y z : Spatial.EuclideanSpace3)
    (L M : ℝ) (hL : 0<L) (hM : 0<M) (hLM : L≤M) (Γ : PhononNumberFormGraph) :
    ‖pekarLocalizedSquareRootField bF A R hR y z M hM Γ-
      pekarLocalizedSquareRootField bF A R hR y z L hL Γ‖≤
      (pekarLocalizedSquareRootFieldConstant A / Real.sqrt L)*‖Γ‖ := by
  rw [pekarLocalizedSquareRootField_eq_sandwich,pekarLocalizedSquareRootField_eq_sandwich]
  have htail := cutoffFieldSandwich_difference unitConfigurationWeight unitConfigurationWeight_measurable
    zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation A z bF
    (pekarTranslatedCutoffSquareRootSobolev R hR y) Pψ
    (-dilationAmplitude (2*Real.pi)) L hL ⟨M,hM⟩ ⟨L,hL⟩ hLM le_rfl
  have hC : fieldSandwichUltravioletConstant (pekarTranslatedCutoffSquareRootSobolev R hR y)
      Pψ 1 (-dilationAmplitude (2*Real.pi)) A≤pekarLocalizedSquareRootFieldConstant A := by
    apply le_trans _ (pekarLocalizedSquareRootField_uniform_constant A R hR hR1 y)
    unfold fieldSandwichUniformConstant
    exact le_add_of_nonneg_right (by positivity)
  rw [← sub_apply]
  apply (ContinuousLinearMap.le_opNorm _
    (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) (by norm_num) ψ Γ)).trans
  rw [groundTensor_norm]
  exact mul_le_mul_of_nonneg_right (htail.trans
    (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg L))) (norm_nonneg Γ)

def pekarLocalizedSquareRootFieldDampingPreimage
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.ElectronPhononSpace :=
  electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
    (numberDampedElectronFieldPreimage A z (pekarInteractionCutoffSmearing L hL) ψ r hr0 hr1 v)

theorem pekarLocalizedSquareRootFieldDampingPreimage_identity
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace)
    (Γ : PhononNumberFormGraph)
    (hΓ : numberDomainEmbedding (1/2) (by norm_num) Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v) :
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume
      (pekarLocalizedSquareRootFieldDampingPreimage bF A R hR y z L hL r hr0.le hr1 v)=
        pekarLocalizedSquareRootField bF A R hR y z L hL Γ := by
  have hnat := DFunLike.congr_fun (electronOperatorAmplification_naturality bF bF
    (pekarLocalizedSquareRootOperator R hR y)
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)))
    (numberDampedElectronFieldPreimage A z (pekarInteractionCutoffSmearing L hL) ψ r hr0.le hr1 v)
  change _= (numberDamping r _).compLpL 2 volume
    (pekarLocalizedSquareRootFieldDampingPreimage bF A R hR y z L hL r hr0.le hr1 v) at hnat
  rw [← hnat]
  rw [ContinuousLinearMap.comp_apply,
    show amplify volume (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le))=
      (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume from rfl,
    numberDampedElectronFieldPreimage_identity A z (pekarInteractionCutoffSmearing L hL) ψ
      r hr0 hr1 v Γ hΓ]
  rfl

theorem pekarLocalizedSquareRootFieldDampingPreimage_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y z : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarLocalizedSquareRootFieldDampingPreimage bF A R hR y z L hL r hr0 hr1 v‖≤
      ((r+r⁻¹)*pekarLocalizedSquareRootFieldConstant A*numberDampingHalfConstant r)*‖v‖ := by
  let X := numberDampingHalfMap r hr0 hr1 v
  change ‖electronOperatorAmplification bF (pekarLocalizedSquareRootOperator R hR y)
    ((r:ℂ) • electronAnnihilationProduct A z (pekarInteractionCutoffSmearing L hL) ψ X+
      ((r⁻¹:ℝ):ℂ) • electronCreationProduct A z (pekarInteractionCutoffSmearing L hL) ψ X)‖≤_
  rw [map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hr0,Real.norm_of_nonneg (inv_nonneg.mpr hr0)]
  have ha := pekarLocalizedSquareRootAnnihilation_norm bF A R hR hR1 y z L hL hL1 X
  have hd := pekarLocalizedSquareRootCreation_norm bF A R hR hR1 y z L hL hL1 X
  calc
    _ ≤ r*(pekarLocalizedSquareRootFieldConstant A*‖X‖)+
        r⁻¹*(pekarLocalizedSquareRootFieldConstant A*‖X‖) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hr0)
        (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hr0))
    _ = ((r+r⁻¹)*pekarLocalizedSquareRootFieldConstant A)*‖X‖ := by ring
    _ ≤ ((r+r⁻¹)*pekarLocalizedSquareRootFieldConstant A)*
        (numberDampingHalfConstant r*‖v‖) := mul_le_mul_of_nonneg_left
      (numberDampingHalfMap_norm r hr0 hr1 v) (mul_nonneg
        (add_nonneg hr0 (inv_nonneg.mpr hr0)) (pekarLocalizedSquareRootFieldConstant_nonneg A))
    _ = _ := by ring

end Spatial.Analysis
