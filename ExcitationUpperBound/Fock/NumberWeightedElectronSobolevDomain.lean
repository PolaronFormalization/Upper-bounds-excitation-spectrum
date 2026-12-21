import ExcitationUpperBound.Analysis.LocalizedCoherentGraphs
import ExcitationUpperBound.Trial.Electron.ElectronNumberGraphAmplification
import ExcitationUpperBound.Fiber.FreeFormRadialNumberGraph
import ExcitationUpperBound.Fiber.PhysicalElectronGradientControl
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-!
# Number-weighted electron Sobolev vectors in the original form domain

Every weak electron H¹ section with values in the original number-half
graph belongs to the physical free-form domain. The value, number family,
and all three momentum actions are retained exactly.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Spatial.Analysis

open MeasureTheory Bosons SpatialInteraction.GrossTransform
open scoped InnerProductSpace

local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "NU" => numberGraphBochnerUnitary
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)

def numberWeightedElectronSobolevAmbient (G : WeightedSobolev) :
    ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace :=
  residualElectronSobolevMap emb G

@[simp] theorem numberWeightedElectronSobolevAmbient_component
    (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    (numberWeightedElectronSobolevAmbient G).val β =
      (emb).compLpL 2 volume (G.val β) := rfl

theorem numberWeightedElectronSobolev_number_ambient (G : WeightedSobolev) :
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
      NU (G.val (SobolevMultiIndex.zero 1))).val =
        (numberWeightedElectronSobolevAmbient G).val (SobolevMultiIndex.zero 1) := by
  change numberGraphIncludeL2 volume Spatial.Bosons.Sector (1/2) (by norm_num)
    (G.val (SobolevMultiIndex.zero 1)) = (emb).compLpL 2 volume (G.val (SobolevMultiIndex.zero 1))
  apply Lp.ext
  filter_upwards [(numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).coeFn_compLp
      (G.val (SobolevMultiIndex.zero 1)),
    (emb).coeFn_compLp (G.val (SobolevMultiIndex.zero 1))] with x hx hy
  change (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)).compLp
      (G.val (SobolevMultiIndex.zero 1)) x = (emb).compLp
      (G.val (SobolevMultiIndex.zero 1)) x
  rw [hx,hy,numberDomainInclusion_apply,numberDomainEmbedding_apply]
  rfl

theorem numberWeightedElectronSobolev_freeForm_mem (G : WeightedSobolev) :
    (numberWeightedElectronSobolevAmbient G).val (SobolevMultiIndex.zero 1) ∈
      freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  constructor
  · rw [freeMomentumModulus_eq_absoluteMomentumPower]
    exact residualElectronSobolev_absoluteMomentum_mem _
  · rw [← numberWeightedElectronSobolev_number_ambient]
    exact physicalNumberGraph_rootNumber_mem _

/-- The unchanged physical form domain, with no extra regularity premise. -/
def numberWeightedElectronSobolevFormInput (G : WeightedSobolev) : Spatial.Bosons.FreeFormDomain :=
  show freeFormOperator.domain from
    ⟨(numberWeightedElectronSobolevAmbient G).val (SobolevMultiIndex.zero 1),
      numberWeightedElectronSobolev_freeForm_mem G⟩

@[simp] theorem numberWeightedElectronSobolevFormInput_val (G : WeightedSobolev) :
    (numberWeightedElectronSobolevFormInput G).val =
      (numberWeightedElectronSobolevAmbient G).val (SobolevMultiIndex.zero 1) := rfl

theorem numberWeightedElectronSobolevFormInput_number (G : WeightedSobolev) :
    freeFormNumberMap (numberWeightedElectronSobolevFormInput G) =
      NU (G.val (SobolevMultiIndex.zero 1)) := by
  apply Subtype.ext
  exact (numberWeightedElectronSobolev_number_ambient G).symm

@[simp] theorem numberWeightedElectronSobolevFormInput_numberFamily (G : WeightedSobolev) :
    originalNumberGraphFamily (numberWeightedElectronSobolevFormInput G) =
      G.val (SobolevMultiIndex.zero 1) := by
  rw [originalNumberGraphFamily,numberWeightedElectronSobolevFormInput_number,
    LinearIsometryEquiv.symm_apply_apply]

theorem numberWeightedElectronSobolevFormInput_momentum (G : WeightedSobolev) (j : Fin 3) :
    freeFormMomentumMap j (numberWeightedElectronSobolevFormInput G) =
      (-Complex.I) • (numberWeightedElectronSobolevAmbient G).val (sobolevFirstIndex j) := by
  let u := numberWeightedElectronSobolevFormInput G
  have hg := (commutatorMomentum_graph j _ _).mp
    ((electronMomentumCoordinate j).mem_graph (freeFormMomentumInputLinear j u))
  change (u.val,freeFormMomentumMap j u) ∈
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph at hg
  exact (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj hg
    (residualElectronSobolev_momentum_graph (numberWeightedElectronSobolevAmbient G) j) rfl

theorem numberWeightedElectronSobolevFormInput_gradient (G : WeightedSobolev) :
    residualElectronGradientNorm (numberWeightedElectronSobolevAmbient G) =
      ‖freeFormRadialMap (numberWeightedElectronSobolevFormInput G)‖ := by
  let u := numberWeightedElectronSobolevFormInput G
  have hn := freeMomentumModulus_norm_sq_of_coordinate_graph u.val
    (freeForm_momentum_mem (show freeFormOperator.domain from u))
    (fun j => (numberWeightedElectronSobolevAmbient G).val (sobolevFirstIndex j))
    (residualElectronSobolev_momentum_graph (numberWeightedElectronSobolevAmbient G))
  unfold residualElectronGradientNorm
  rw [← hn,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem numberWeightedElectronSobolevFormInput_numberHalf (G : WeightedSobolev) :
    Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput (numberWeightedElectronSobolevFormInput G)) =
      numberHalfMap.compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)) := by
  apply (Spatial.Bosons.physicalNumberPower (1/2)).mem_graph_snd_inj
    ((Spatial.Bosons.physicalNumberPower (1/2)).mem_graph _)
    (numberGraphInclude_numberHalf_graph (G.val (SobolevMultiIndex.zero 1)))
  exact (numberWeightedElectronSobolev_number_ambient G).symm


theorem numberWeightedElectronSobolevFormInput_norm (G : WeightedSobolev) :
    ‖numberWeightedElectronSobolevFormInput G‖ ≤ ‖G‖ := by
  have hemb : ‖emb‖ ≤ (1 : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      simpa only [one_mul] using numberDomainEmbedding_norm (1/2) (by norm_num) u
  have hc (β : SobolevMultiIndex 1) :
      ‖(numberWeightedElectronSobolevAmbient G).val β‖ ≤ ‖G.val β‖ := by
    change ‖(emb).compLpL 2 volume (G.val β)‖ ≤ _
    exact ((emb).norm_compLp_le (G.val β)).trans
      ((mul_le_mul_of_nonneg_right hemb (norm_nonneg _)).trans_eq (one_mul _))
  have hsum : (∑ j : Fin 3, ‖(numberWeightedElectronSobolevAmbient G).val (sobolevFirstIndex j)‖^2) ≤
      ∑ j : Fin 3, ‖G.val (sobolevFirstIndex j)‖^2 :=
    Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc _)
  have hn := freeForm_radial_number_norm_sq (numberWeightedElectronSobolevFormInput G)
  rw [originalNumberGraphFamilyCLM_apply,numberWeightedElectronSobolevFormInput_numberFamily,
    ← numberWeightedElectronSobolevFormInput_gradient,residualElectronGradientNorm,
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at hn
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hn,residualElectronSobolevSpace_norm_sq,sum_sobolevOrderOneIndex]
  linarith

def numberWeightedElectronSobolevFormLinear : WeightedSobolev →ₗ[ℂ] Spatial.Bosons.FreeFormDomain where
  toFun := numberWeightedElectronSobolevFormInput
  map_add' G K := by
    apply Subtype.ext
    change (emb).compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)+K.val (SobolevMultiIndex.zero 1)) = _
    exact map_add _ _ _
  map_smul' c G := by
    apply Subtype.ext
    change (emb).compLpL 2 volume (c • G.val (SobolevMultiIndex.zero 1)) = _
    exact map_smul _ _ _

/-- A bounded map into the original physical graph, with operator norm at most one. -/
def numberWeightedElectronSobolevFormMap : WeightedSobolev →L[ℂ] Spatial.Bosons.FreeFormDomain :=
  numberWeightedElectronSobolevFormLinear.mkContinuous 1 fun G => by
    change ‖numberWeightedElectronSobolevFormInput G‖ ≤ 1*‖G‖
    simpa only [one_mul] using numberWeightedElectronSobolevFormInput_norm G

@[simp] theorem numberWeightedElectronSobolevFormMap_apply (G : WeightedSobolev) :
    numberWeightedElectronSobolevFormMap G = numberWeightedElectronSobolevFormInput G := rfl

/-- A physical value or derivative component, forgetting only the number weight. -/
def numberWeightedElectronSobolevComponent (β : SobolevMultiIndex 1) :
    WeightedSobolev →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  ((emb).compLpL 2 volume).comp (residualElectronComponentCLM β)

@[simp] theorem numberWeightedElectronSobolevComponent_apply
    (β : SobolevMultiIndex 1) (G : WeightedSobolev) :
    numberWeightedElectronSobolevComponent β G =
      (numberWeightedElectronSobolevAmbient G).val β := rfl

end Spatial.Analysis
