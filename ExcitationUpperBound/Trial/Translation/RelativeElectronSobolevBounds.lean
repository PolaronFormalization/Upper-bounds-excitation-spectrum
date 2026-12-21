import ExcitationUpperBound.Trial.Translation.RelativeElectronSobolevSections

/-! Norm bounds and exact representatives for the physical translated
number-weighted electron sections. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

section GeneralMaps
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem residualElectronSobolevMap_norm_le (T : H →L[ℂ] K)
    (G : ResidualElectronSobolevSpace H) :
    ‖residualElectronSobolevMap T G‖ ≤ ‖T‖*‖G‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [residualElectronSobolevSpace_norm_sq,mul_pow,residualElectronSobolevSpace_norm_sq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β _
  change ‖T.compLpL 2 volume (G.val β)‖^2 ≤ ‖T‖^2*‖G.val β‖^2
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (T.norm_compLp_le _)

theorem compLpL_norm_eq_of_norm_map (T : H →L[ℂ] K) (hT : ∀ u, ‖T u‖=‖u‖)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖T.compLpL 2 volume F‖=‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLpL F] with x hx
  rw [hx,hT]

theorem residualElectronSobolevMap_norm_eq (T : H →L[ℂ] K) (hT : ∀ u,‖T u‖=‖u‖)
    (G : ResidualElectronSobolevSpace H) :
    ‖residualElectronSobolevMap T G‖=‖G‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [residualElectronSobolevSpace_norm_sq,residualElectronSobolevSpace_norm_sq]
  apply Finset.sum_congr rfl
  intro β _
  exact congrArg (fun a : ℝ => a^2) (compLpL_norm_eq_of_norm_map T hT (G.val β))

theorem bochnerTranslationL2_map (T : H →L[ℂ] K) (y : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronTranslationL2 y (T.compLpL 2 volume F) =
      T.compLpL 2 volume (electronTranslationL2 y F) := by
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [electronTranslationL2_ae y (T.compLpL 2 volume F),
    hp.ae (T.coeFn_compLpL F),T.coeFn_compLpL (electronTranslationL2 y F),
    electronTranslationL2_ae y F] with x ht hf hm he
  rw [ht,hf,hm,he]
end GeneralMaps

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "W" => weylWeightedMap (1/2) (by norm_num) (by norm_num)

theorem electronFiberNumberTranslate_norm (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P y : Spatial.EuclideanSpace3)
    (G : WeightedSobolev) :
    ‖electronFiberNumberTranslate b bN P y G‖=‖G‖ := by
  rw [electronFiberNumberTranslate,residualElectronSobolevMap_norm_eq
    (fiberNumberTranslation b P y) (fiberNumberTranslation_norm b P y),
    electronSobolevTranslation_norm]

theorem electronWeylNumberSection_norm_le (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev) :
    ‖electronWeylNumberSection g G‖ ≤ ‖W g‖*‖G‖ :=
  residualElectronSobolevMap_norm_le (W g) G

theorem electronWeylNumberSection_component_ae (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev)
    (β : SobolevMultiIndex 1) :
    (electronWeylNumberSection g G).val β =ᵐ[volume] fun x => W g (G.val β x) :=
  (W g).coeFn_compLpL (G.val β)

theorem electronFiberNumberTranslate_component_ae (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P y : Spatial.EuclideanSpace3)
    (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    (electronFiberNumberTranslate b bN P y G).val β =ᵐ[volume]
      fun x => fiberNumberTranslation b P y (G.val β (x+y)) := by
  rw [electronFiberNumberTranslate_component]
  filter_upwards [(fiberNumberTranslation b P y).coeFn_compLpL (electronTranslationL2 y (G.val β)),
    electronTranslationL2_ae y (G.val β)] with x ht he
  rw [ht,he]

theorem electronRelativeNumberSection_component_ae (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    (electronRelativeNumberSection b bN P g y G).val β =ᵐ[volume]
      fun x => relativeFiberNumberTranslation b P g y (G.val β (x+y)) := by
  rw [electronRelativeNumberSection_component]
  filter_upwards [(relativeFiberNumberTranslation b P g y).coeFn_compLpL
      (electronTranslationL2 y (G.val β)),electronTranslationL2_ae y (G.val β)] with x ht he
  rw [ht,he]

theorem electronRelativeNumberSection_ambient_component (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    numberWeightedElectronSobolevComponent β (electronRelativeNumberSection b bN P g y G) =
      (relativeFiberTranslation b P g y).compLpL 2 volume
        (electronTranslationL2 y (numberWeightedElectronSobolevComponent β G)) := by
  rw [electronRelativeNumberSection,numberWeightedElectronSobolevMap_component
    (relativeFiberNumberTranslation b P g y) (relativeFiberTranslation b P g y)
    (relativeFiberNumberTranslation_embedding b P g y)]
  change (relativeFiberTranslation b P g y).compLpL 2 volume
    ((emb).compLpL 2 volume ((electronSobolevTranslation bN y G).val β)) = _
  rw [electronSobolevTranslation_component,← bochnerTranslationL2_map]
  rfl

/-- Undoing the conjugation gives exactly the original physical translate. -/
theorem electronRelativeNumberSection_weyl (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (G : WeightedSobolev) :
    electronWeylNumberSection g (electronRelativeNumberSection b bN P g y G) =
      electronFiberNumberTranslate b bN P y (electronWeylNumberSection g G) := by
  apply Subtype.ext
  apply PiLp.ext
  intro β
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [electronWeylNumberSection_component_ae g (electronRelativeNumberSection b bN P g y G) β,
    electronRelativeNumberSection_component_ae b bN P g y G β,
    electronFiberNumberTranslate_component_ae b bN P y (electronWeylNumberSection g G) β,
    hp.ae (electronWeylNumberSection_component_ae g G β)] with x hw hr ht hgw
  rw [hw,hr,ht,hgw]
  apply numberDomainEmbedding_injective (1/2) (by norm_num)
  have he (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) : emb (W f u)=Spatial.Bosons.weylUnitary f (emb u) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f u
  rw [he,relativeFiberNumberTranslation_embedding,fiberNumberTranslation_embedding,he,
    relativeFiberTranslation_apply,LinearIsometryEquiv.apply_symm_apply]

end Spatial
