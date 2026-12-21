import ExcitationUpperBound.Trial.Correction.SelectedCorrectionLocal
import ExcitationUpperBound.Trial.Correction.SelectedCorrectionEnergyBounds

/-! The actual centered correction kernel, identified componentwise with
the unchanged polarized full-space energy on the relative weighted graph. -/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]

theorem pekarCorrectionSobolevSection_ambient
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    numberWeightedElectronSobolevAmbient (pekarCorrectionSobolevSection bF R hR L hL Γ)=
      pekarCorrectionPhysicalSobolev bF R hR L hL Γ := by
  apply Subtype.ext
  apply PiLp.ext
  intro β
  exact pekarCorrectionSobolevSection_component_ambient bF R hR L hL Γ β

theorem electronRelativeNumberSection_ambient
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) :
    numberWeightedElectronSobolevAmbient
      (electronRelativeNumberSection b (electronNumberGraphBasis bF) P g y G)=
      residualElectronSobolevMap (relativeFiberTranslation b P g y)
        (electronSobolevTranslation bF y (numberWeightedElectronSobolevAmbient G)) := by
  apply Subtype.ext
  apply PiLp.ext
  intro β
  change numberWeightedElectronSobolevComponent β
    (electronRelativeNumberSection b (electronNumberGraphBasis bF) P g y G)=_
  rw [electronRelativeNumberSection_ambient_component]
  change _=(relativeFiberTranslation b P g y).compLpL 2 volume
    ((electronSobolevTranslation bF y (numberWeightedElectronSobolevAmbient G)).val β)
  rw [electronSobolevTranslation_component]
  rfl

theorem pekarCorrectionElectronCoefficient_weightedSobolev
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    let G := pekarCorrectionSobolevSection bF R hR L hL Γ
    pekarCorrectionElectronCoefficient b bF R hR L hL Γ α P y=
      pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy (numberWeightedElectronSobolevAmbient G)
          (numberWeightedElectronSobolevAmbient (electronRelativeNumberSection b
            (electronNumberGraphBasis bF) P (pekarCoherentDisplacement α P) y G)) := by
  dsimp only
  rw [electronRelativeNumberSection_ambient,pekarCorrectionSobolevSection_ambient]
  rfl

def pekarCorrectionCenteredKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3) : ℂ :=
  pekarCorrectionElectronCoefficient b bF R hR L hL Γ α P y+
    ((α⁻¹^2:ℝ):ℂ)*pekarCorrectionNumberCoefficient b bF R hR L hL Γ α P y+
    pekarCorrectionShiftedFieldCoefficient b bF R hR L hL Γ α hα P y
      (momentumDressedPekarField α P)

theorem pekarCorrectionCenteredKernel_weightedSobolev
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph)
    (α : ℝ) (hα : 1≤α) (P y : Spatial.EuclideanSpace3) :
    let G := pekarCorrectionSobolevSection bF R hR L hL Γ
    let K := electronRelativeNumberSection b (electronNumberGraphBasis bF) P
      (pekarCoherentDisplacement α P) y G
    pekarCorrectionCenteredKernel b bF R hR L hL Γ α hα P y=
      pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy (numberWeightedElectronSobolevAmbient G) (numberWeightedElectronSobolevAmbient K)+
      ((α⁻¹^2:ℝ):ℂ)*⟪numberHalfMap.compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)),
        numberHalfMap.compLpL 2 volume (K.val (SobolevMultiIndex.zero 1))⟫_ℂ+
      pekarShiftedFullSpacePairing α hα (momentumDressedPekarField α P) G K := by
  dsimp only
  rw [pekarCorrectionCenteredKernel,pekarCorrectionElectronCoefficient_weightedSobolev]
  rfl

end Spatial
