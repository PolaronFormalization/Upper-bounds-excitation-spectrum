import ExcitationUpperBound.Fock.NumberWeightedElectronSobolevDomain
import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphTranslations
import ExcitationUpperBound.Fock.ConstantWeylNumberGraphFamily
import ExcitationUpperBound.Trial.Projection.FiberProjectionNumberEnergy

/-! Physical electron translations and coherent relative translations on
the original number-weighted weak H¹ graph. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Spatial

open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "W" => weylWeightedMap (1/2) (by norm_num) (by norm_num)

def electronWeylNumberSection (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev) : WeightedSobolev :=
  residualElectronSobolevMap (W g) G

def electronFiberNumberTranslate (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P y : Spatial.EuclideanSpace3)
    (G : WeightedSobolev) : WeightedSobolev :=
  residualElectronSobolevMap (fiberNumberTranslation b P y) (electronSobolevTranslation bN y G)

/-- The exact conjugated relative unitary on the complete number-half graph. -/
def relativeFiberNumberTranslation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) :
    PhononNumberFormGraph →L[ℂ] PhononNumberFormGraph :=
  (W (-g)).comp ((fiberNumberTranslation b P y).comp (W g))

theorem relativeFiberNumberTranslation_embedding (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    emb (relativeFiberNumberTranslation b P g y u) =
      relativeFiberTranslation b P g y (emb u) := by
  have hw (f : Spatial.Bosons.OneBoson) (v : PhononNumberFormGraph) : emb (W f v) = Spatial.Bosons.weylUnitary f (emb v) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f v
  simp only [relativeFiberNumberTranslation,ContinuousLinearMap.comp_apply,
    hw,fiberNumberTranslation_embedding]
  rw [relativeFiberTranslation_apply,Spatial.Bosons.weylUnitary_symm]

/-- The actual positive electron translate with the conjugated Fock relative unitary. -/
def electronRelativeNumberSection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (G : WeightedSobolev) : WeightedSobolev :=
  residualElectronSobolevMap (relativeFiberNumberTranslation b P g y)
    (electronSobolevTranslation bN y G)

theorem electronWeylNumberSection_component (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev)
    (β : SobolevMultiIndex 1) :
    (electronWeylNumberSection g G).val β = (W g).compLpL 2 volume (G.val β) := rfl

theorem electronFiberNumberTranslate_component (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P y : Spatial.EuclideanSpace3)
    (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    (electronFiberNumberTranslate b bN P y G).val β =
      (fiberNumberTranslation b P y).compLpL 2 volume (electronTranslationL2 y (G.val β)) := by
  change (fiberNumberTranslation b P y).compLpL 2 volume
    ((electronSobolevTranslation bN y G).val β) = _
  rw [electronSobolevTranslation_component]

theorem electronRelativeNumberSection_component (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    (electronRelativeNumberSection b bN P g y G).val β =
      (relativeFiberNumberTranslation b P g y).compLpL 2 volume
        (electronTranslationL2 y (G.val β)) := by
  change (relativeFiberNumberTranslation b P g y).compLpL 2 volume
    ((electronSobolevTranslation bN y G).val β) = _
  rw [electronSobolevTranslation_component]

theorem numberWeightedElectronSobolevMap_component
    (T : PhononNumberFormGraph →L[ℂ] PhononNumberFormGraph)
    (A : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) (h : ∀ u, emb (T u)=A (emb u))
    (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    numberWeightedElectronSobolevComponent β (residualElectronSobolevMap T G) =
      A.compLpL 2 volume (numberWeightedElectronSobolevComponent β G) := by
  apply Lp.ext
  filter_upwards [(emb).coeFn_compLpL (T.compLpL 2 volume (G.val β)),
    T.coeFn_compLpL (G.val β),A.coeFn_compLpL (numberWeightedElectronSobolevComponent β G),
    (emb).coeFn_compLpL (G.val β)] with x he ht ha hg
  change ((emb).compLpL 2 volume (T.compLpL 2 volume (G.val β))) x = _
  rw [he,ht,ha]
  change numberWeightedElectronSobolevComponent β G x = emb (G.val β x) at hg
  rw [hg,h]

theorem electronWeylNumberSection_ambient_component (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev)
    (β : SobolevMultiIndex 1) :
    numberWeightedElectronSobolevComponent β (electronWeylNumberSection g G) =
      (Spatial.Bosons.weylUnitary g).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (numberWeightedElectronSobolevComponent β G) :=
  numberWeightedElectronSobolevMap_component (W g)
    (Spatial.Bosons.weylUnitary g).toContinuousLinearEquiv.toContinuousLinearMap
    (weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) g) G β

theorem electronWeylNumberSection_formInput (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev) :
    numberWeightedElectronSobolevFormInput (electronWeylNumberSection g G) =
      constantWeylFormInput g (numberWeightedElectronSobolevFormInput G) := by
  apply Subtype.ext
  change numberWeightedElectronSobolevComponent (SobolevMultiIndex.zero 1)
    (electronWeylNumberSection g G) = _
  rw [electronWeylNumberSection_ambient_component]
  exact (fiberWeyl_const_eq_amplify g (numberWeightedElectronSobolevFormInput G).val).symm

end Spatial
