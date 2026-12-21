import ExcitationUpperBound.Trial.Electron.ElectronTranslationPairing
import ExcitationUpperBound.Energy.Cross.CrossEnergyCoefficient
import ExcitationUpperBound.Trial.Gram.SelectedCorrectedGram

/-! The literal finite-cutoff mixed field kernel of the physical product
and correction. Its square-root factorization is an identity on the
original Bochner electron Hilbert space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Spatial
open Analysis Bosons
variable {I J : Type*}

/-- Electron-weighted ordinary cutoff field after a specified one-particle
projection. Both original annihilation and creation are retained. -/
def pekarCutoffElectronFieldProduct (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (M : ℝ) (hM : 0<M) (Γ : PhononNumberFormGraph) : Spatial.Bosons.ElectronPhononSpace :=
  electronAnnihilationProduct A 0 (pekarInteractionCutoffSmearing M hM)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ+
  electronCreationProduct A 0 (pekarInteractionCutoffSmearing M hM)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) Γ

/-- The actual relative mixed overlap with the compact physical correction. -/
def pekarCrossFieldKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪pekarCutoffElectronFieldProduct A M hM (numberGraphToFormGraph Γ),
    (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).compLpL 2 volume
      (electronTranslationL2 y
        ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val
          (SobolevMultiIndex.zero 1)))⟫_ℂ

local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

/-- The regular response factor on the right of every mixed field kernel. -/
def pekarSquareRootResponse (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) : Spatial.Bosons.ElectronPhononSpace :=
  electronOperatorAmplification bF S (pekarCorrectionPhysicalField L hL Γ)

theorem pekarCrossFieldKernel_squareRoot [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) :
    pekarCrossFieldKernel b bF A α P R hR L hL M hM Γ y=
      ⟪pekarLocalizedSquareRootField bF A R hR (-y) 0 M hM (numberGraphToFormGraph Γ),
        (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).compLpL 2 volume
          (pekarSquareRootResponse bF L hL Γ)⟫_ℂ := by
  unfold pekarCrossFieldKernel
  rw [pekarCorrectionPhysicalSobolev_value_cutoff,
    pekarTranslatedCorrection_pairing_squareRoot]
  rfl

theorem relativeFiberTranslation_add
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (x y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    relativeFiberTranslation b P g x (relativeFiberTranslation b P g y u)=
      relativeFiberTranslation b P g (x+y) u := by
  simp only [relativeFiberTranslation_apply,LinearIsometryEquiv.apply_symm_apply,
    fiberTranslation_add]

theorem relativeFiberTranslation_zero
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.BosonicFockSpace) : relativeFiberTranslation b P g 0 u=u := by
  simp only [relativeFiberTranslation_apply,fiberTranslation_zero,
    LinearIsometryEquiv.symm_apply_apply]

theorem relativeFiberTranslation_inner
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪relativeFiberTranslation b P g y u,relativeFiberTranslation b P g y v⟫_ℂ=⟪u,v⟫_ℂ := by
  exact LinearIsometry.inner_map_map
    ⟨(relativeFiberTranslation b P g y).toLinearMap,relativeFiberTranslation_norm b P g y⟩ u v

theorem relativeFiberTranslation_inner_neg
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪u,relativeFiberTranslation b P g y v⟫_ℂ=
      conj ⟪v,relativeFiberTranslation b P g (-y) u⟫_ℂ := by
  have h := relativeFiberTranslation_inner b P g (-y) u (relativeFiberTranslation b P g y v)
  rw [relativeFiberTranslation_add,neg_add_cancel,relativeFiberTranslation_zero] at h
  rw [← h,inner_conj_symm]

theorem relativeFiberTranslation_electron_inner_neg
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (U V : Spatial.Bosons.ElectronPhononSpace) :
    ⟪U,(relativeFiberTranslation b P g y).compLpL 2 volume V⟫_ℂ=
      conj ⟪V,(relativeFiberTranslation b P g (-y)).compLpL 2 volume U⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [(relativeFiberTranslation b P g y).coeFn_compLpL V,
    (relativeFiberTranslation b P g (-y)).coeFn_compLpL U] with x hv hu
  rw [hv,hu]
  exact relativeFiberTranslation_inner_neg b P g y (U x) (V x)

/-- Reversal puts the fixed regular response on the left. Consequently
removing the Fock translation only needs the response's proved momentum
modulus, never a momentum bound on the ultraviolet left field. -/
theorem pekarCrossFieldKernel_reversed [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) :
    pekarCrossFieldKernel b bF A α P R hR L hL M hM Γ y=
      conj ⟪pekarSquareRootResponse bF L hL Γ,
        (relativeFiberTranslation b P (pekarCoherentDisplacement α P) (-y)).compLpL 2 volume
          (pekarLocalizedSquareRootField bF A R hR (-y) 0 M hM (numberGraphToFormGraph Γ))⟫_ℂ := by
  rw [pekarCrossFieldKernel_squareRoot,relativeFiberTranslation_electron_inner_neg]

end Spatial
