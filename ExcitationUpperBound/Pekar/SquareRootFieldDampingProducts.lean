import ExcitationUpperBound.Pekar.SquareRootFieldProducts

/-! Literal damping preimages of the square-root reduced-inverse field
with any scalar H¹ electron factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial.Analysis
open Bosons
variable {I : Type*}
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

def pekarSquareRootFieldProductDampingPreimage
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L) (χ : SobolevWeakSpace 1)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.ElectronPhononSpace :=
  electronOperatorAmplification bF S
    (numberDampedElectronFieldPreimage A z (pekarInteractionCutoffSmearing L hL)
      (χ.val (SobolevMultiIndex.zero 1)) r hr0 hr1 v)

theorem pekarSquareRootFieldProductDampingPreimage_identity
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L) (χ : SobolevWeakSpace 1)
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace)
    (Γ : PhononNumberFormGraph)
    (hΓ : numberDomainEmbedding (1/2) (by norm_num) Γ=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) v) :
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume
      (pekarSquareRootFieldProductDampingPreimage bF A z L hL χ r hr0.le hr1 v)=
      electronOperatorAmplification bF S
        (electronAnnihilationProduct A z (pekarInteractionCutoffSmearing L hL)
          (χ.val (SobolevMultiIndex.zero 1)) Γ+
        electronCreationProduct A z (pekarInteractionCutoffSmearing L hL)
          (χ.val (SobolevMultiIndex.zero 1)) Γ) := by
  have h := DFunLike.congr_fun (electronOperatorAmplification_naturality bF bF S
    (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)))
    (numberDampedElectronFieldPreimage A z (pekarInteractionCutoffSmearing L hL)
      (χ.val (SobolevMultiIndex.zero 1)) r hr0.le hr1 v)
  change electronOperatorAmplification bF S
    ((numberDamping r _).compLpL 2 volume _)=
    (numberDamping r _).compLpL 2 volume
      (pekarSquareRootFieldProductDampingPreimage bF A z L hL χ r hr0.le hr1 v) at h
  rw [← h,numberDampedElectronFieldPreimage_identity A z _ _ r hr0 hr1 v Γ hΓ]

theorem pekarSquareRootFieldProductDampingPreimage_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (z : Spatial.EuclideanSpace3) (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (χ : SobolevWeakSpace 1)
    (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (v : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarSquareRootFieldProductDampingPreimage bF A z L hL χ r hr0 hr1 v‖≤
      ((r+r⁻¹)*pekarSquareRootFieldProductConstant A*numberDampingHalfConstant r)*‖χ‖*‖v‖ := by
  let X := numberDampingHalfMap r hr0 hr1 v
  change ‖electronOperatorAmplification bF S
    ((r:ℂ) • electronAnnihilationProduct A z (pekarInteractionCutoffSmearing L hL)
      (χ.val (SobolevMultiIndex.zero 1)) X+
    ((r⁻¹:ℝ):ℂ) • electronCreationProduct A z (pekarInteractionCutoffSmearing L hL)
      (χ.val (SobolevMultiIndex.zero 1)) X)‖≤_
  rw [map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hr0,Real.norm_of_nonneg (inv_nonneg.mpr hr0)]
  have ha := pekarSquareRootAnnihilationProduct_norm bF A z L hL hL1 χ X
  have hd := pekarSquareRootCreationProduct_norm bF A z L hL hL1 χ X
  calc
    _ ≤ r*(pekarSquareRootFieldProductConstant A*‖χ‖*‖X‖)+
        r⁻¹*(pekarSquareRootFieldProductConstant A*‖χ‖*‖X‖) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hr0)
        (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hr0))
    _ = ((r+r⁻¹)*pekarSquareRootFieldProductConstant A*‖χ‖)*‖X‖ := by ring
    _ ≤ ((r+r⁻¹)*pekarSquareRootFieldProductConstant A*‖χ‖)*
        (numberDampingHalfConstant r*‖v‖) := mul_le_mul_of_nonneg_left
      (numberDampingHalfMap_norm r hr0 hr1 v) (by
        positivity [pekarSquareRootFieldProductConstant_nonneg A])
    _ = _ := by ring

/-- The original number graph has the canonical damping lift whenever
the ambient equality holds. This also supplies its quantitative norm. -/
theorem electronNumberSection_norm_of_damping_preimage
    (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (Z : Spatial.Bosons.ElectronPhononSpace)
    (hU : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U=
      (numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).compLpL 2 volume Z) :
    ‖U‖≤numberDampingHalfConstant r*‖Z‖ := by
  have he : U=(numberDampingHalfMap r hr0.le hr1).compLpL 2 volume Z := by
    have ha := (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U
    rw [hU] at ha
    apply Lp.ext
    filter_upwards [ha,(numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)).coeFn_compLpL Z,
      (numberDampingHalfMap r hr0.le hr1).coeFn_compLpL Z] with x ha hd hh
    apply numberFormGraph_embedding_injective
    rw [hh,numberDampingHalfMap_ambient]
    exact ha.symm.trans hd
  rw [he]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(numberDampingHalfMap r hr0.le hr1).coeFn_compLpL Z] with x hx
  rw [hx]
  exact numberDampingHalfMap_norm r hr0.le hr1 (Z x)

end Spatial.Analysis
