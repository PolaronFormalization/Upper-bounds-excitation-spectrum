import ExcitationUpperBound.Energy.Cross.CrossFieldKernel
import ExcitationUpperBound.Energy.Correction.CorrectionWeylCoefficients
import ExcitationUpperBound.Pekar.SquareRootFieldDampingProducts

/-! The literal square-root response factors in the original number-half
graph. Their damping and vacuum properties are proved on the ambient
Bochner carrier before any Gaussian comparison. -/
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter
namespace Spatial
open Analysis Bosons
variable {I : Type*}
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

def pekarSquareRootResponseSection (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  electronOperatorAmplification (electronNumberGraphBasis bF) S (pekarCorrectionFieldSection L hL Γ)

theorem pekarSquareRootResponseSection_ambient
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (pekarSquareRootResponseSection bF L hL Γ)=pekarSquareRootResponse bF L hL Γ := by
  rw [pekarSquareRootResponseSection,electronOperatorAmplification_ambient_map]
  rfl

def pekarLocalizedSquareRootFieldSection
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M)
    (Γ : PhononNumberGraph) : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  electronOperatorAmplification (electronNumberGraphBasis bF)
    (pekarLocalizedSquareRootOperator R hR y)
    (numberWeightedElectronField A z (pekarInteractionCutoffSmearing M hM) ψ Γ)

theorem pekarLocalizedSquareRootFieldSection_ambient
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M)
    (Γ : PhononNumberGraph) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (pekarLocalizedSquareRootFieldSection bF A R hR y z M hM Γ)=
        pekarLocalizedSquareRootField bF A R hR y z M hM (numberGraphToFormGraph Γ) := by
  rw [pekarLocalizedSquareRootFieldSection,electronOperatorAmplification_ambient_map,
    numberWeightedElectronField_ambient_eq_products]
  rfl

/-- The fixed response preimage is an explicit sum of original creation
and annihilation followed by the actual reduced square root. -/
def pekarSquareRootResponseDampingPreimage
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.ElectronPhononSpace :=
  pekarSquareRootFieldProductDampingPreimage bF pekarComplexInternalProjection 0
    L hL pekarCenteredMinimizer r hr0 hr1 v

def pekarSquareRootResponseDampingConstant (r : ℝ) : ℝ :=
  (r+r⁻¹)*pekarSquareRootFieldProductConstant pekarComplexInternalProjection*
    numberDampingHalfConstant r*‖pekarCenteredMinimizer‖

theorem pekarSquareRootResponseDampingConstant_nonneg {r : ℝ} (hr : 0≤r) :
    0≤pekarSquareRootResponseDampingConstant r := by
  unfold pekarSquareRootResponseDampingConstant
  positivity [pekarSquareRootFieldProductConstant_nonneg pekarComplexInternalProjection,
    numberDampingHalfConstant_nonneg r]

theorem pekarSquareRootResponseDampingPreimage_identity
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v) :
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume
      (pekarSquareRootResponseDampingPreimage bF L hL r hr0.le hr1 v)=
        pekarSquareRootResponse bF L hL Γ := by
  have hh : numberDomainEmbedding (1/2) (by norm_num) (numberGraphToFormGraph Γ)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v := by
    rw [numberGraphToFormGraph_embedding]
    exact hΓ
  have hp := pekarCorrectionPhysicalField_eq_parts L hL Γ
  rw [numberGraphFormInclusion_apply] at hp
  rw [pekarSquareRootResponseDampingPreimage,
    pekarSquareRootFieldProductDampingPreimage_identity bF _ _ L hL _ r hr0 hr1 v _ hh,← hp]
  rfl

theorem pekarSquareRootResponseDampingPreimage_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarSquareRootResponseDampingPreimage bF L hL r hr0 hr1 v‖≤
      pekarSquareRootResponseDampingConstant r*‖v‖ :=
  pekarSquareRootFieldProductDampingPreimage_norm bF _ _ L hL hL1 _ r hr0 hr1 v

theorem pekarSquareRootResponseSection_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L) (hL1 : 1≤L)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v) :
    ‖pekarSquareRootResponseSection bF L hL Γ‖≤
      numberDampingHalfConstant r*pekarSquareRootResponseDampingConstant r*‖v‖ := by
  have h := electronNumberSection_norm_of_damping_preimage r hr0 hr1
    (pekarSquareRootResponseSection bF L hL Γ)
    (pekarSquareRootResponseDampingPreimage bF L hL r hr0.le hr1 v) (by
      rw [pekarSquareRootResponseSection_ambient,
        pekarSquareRootResponseDampingPreimage_identity bF L hL r hr0 hr1 v Γ hΓ])
  exact h.trans ((mul_le_mul_of_nonneg_left
    (pekarSquareRootResponseDampingPreimage_norm bF L hL hL1 r hr0.le hr1 v)
      (numberDampingHalfConstant_nonneg r)).trans_eq (by ring))

theorem pekarLocalizedSquareRootFieldSection_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (y z : Spatial.EuclideanSpace3)
    (M : ℝ) (hM : 0<M) (hM1 : 1≤M)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) (Γ : PhononNumberGraph)
    (hΓ : numberDomainEmbedding 1 zero_le_one Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v) :
    ‖pekarLocalizedSquareRootFieldSection bF A R hR y z M hM Γ‖≤
      (r+r⁻¹)*pekarLocalizedSquareRootFieldConstant A*(numberDampingHalfConstant r)^2*‖v‖ := by
  have hh : numberDomainEmbedding (1/2) (by norm_num) (numberGraphToFormGraph Γ)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v := by
    rw [numberGraphToFormGraph_embedding]
    exact hΓ
  have h := electronNumberSection_norm_of_damping_preimage r hr0 hr1
    (pekarLocalizedSquareRootFieldSection bF A R hR y z M hM Γ)
    (pekarLocalizedSquareRootFieldDampingPreimage bF A R hR y z M hM r hr0.le hr1 v) (by
      rw [pekarLocalizedSquareRootFieldSection_ambient,
        pekarLocalizedSquareRootFieldDampingPreimage_identity bF A R hR y z M hM r hr0 hr1 v _ hh])
  exact h.trans ((mul_le_mul_of_nonneg_left
    (pekarLocalizedSquareRootFieldDampingPreimage_norm bF A R hR hR1 y z M hM hM1 r hr0.le hr1 v)
      (numberDampingHalfConstant_nonneg r)).trans_eq (by ring))

/-- The projected source field preserves every actual translation vacuum
direction, as an almost-everywhere statement on the original number graph. -/
theorem pekarInternalElectronField_vacuum_ae
    (z : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M) (f : Spatial.Bosons.OneBoson)
    (hf : pekarComplexInternalProjection f=0) (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0) :
    ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f
      (numberWeightedElectronField pekarComplexInternalProjection z
        (pekarInteractionCutoffSmearing M hM) ψ Γ x)=0 := by
  have h := numberWeightedElectronField_vacuum_direction pekarComplexInternalProjection z
    (pekarInteractionCutoffSmearing M hM) ψ f (pekarInternalSmearing_vacuum_direction f hf z _) Γ hΓ
  have ha := (ordinaryAnnihilationHalfMap f).coeFn_compLpL
    (numberWeightedElectronField pekarComplexInternalProjection z
      (pekarInteractionCutoffSmearing M hM) ψ Γ)
  rw [h] at ha
  filter_upwards [ha,Lp.coeFn_zero Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)] with x ha hz
  exact ha.symm.trans hz

theorem pekarSquareRootResponseSection_vacuum_ae
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L)
    (f : Spatial.Bosons.OneBoson) (hf : pekarComplexInternalProjection f=0) (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0) :
    ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f (pekarSquareRootResponseSection bF L hL Γ x)=0 :=
  electronNumberSection_vacuum_map bF S f _
    (pekarInternalElectronField_vacuum_ae 0 L hL f hf Γ hΓ)

theorem pekarLocalizedSquareRootInternalSection_vacuum_ae
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (y z : Spatial.EuclideanSpace3) (M : ℝ) (hM : 0<M)
    (f : Spatial.Bosons.OneBoson) (hf : pekarComplexInternalProjection f=0) (Γ : PhononNumberGraph)
    (hΓ : ordinaryAnnihilationHalfMap f (numberGraphToFormGraph Γ)=0) :
    ∀ᵐ x ∂volume,ordinaryAnnihilationHalfMap f
      (pekarLocalizedSquareRootFieldSection bF pekarComplexInternalProjection R hR y z M hM Γ x)=0 :=
  electronNumberSection_vacuum_map bF (pekarLocalizedSquareRootOperator R hR y) f _
    (pekarInternalElectronField_vacuum_ae z M hM f hf Γ hΓ)

end Spatial
