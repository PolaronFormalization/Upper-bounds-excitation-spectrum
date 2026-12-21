import ExcitationUpperBound.Trial.Projection.FiberProjectionNumberDomain
import ExcitationUpperBound.Trial.Projection.FiberProjectionOverlap
import StrongCoupling.Spatial.Fock.FieldConjugation

/-!
# Cutoff field actions on the physical trial projection

The translated smearing and the Weyl scalar shift are retained exactly.
These identities apply to every square-integrable smearing, hence to each
physical ultraviolet cutoff before the established singular form limit.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

theorem fiberNumberTranslation_field
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P x : Spatial.EuclideanSpace3)
    (h : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap h (fiberNumberTranslation b P x u) =
      fiberTranslation b P x (ordinaryFieldHalfMap (oneBosonTranslation x h) u) := by
  have hc := secondQuantization_field b (oneBosonTranslation (-x))
    (oneBosonTranslation x h) u
  have hh : oneBosonTranslation (-x) (oneBosonTranslation x h) = h := by
    simp only [oneBosonTranslation_apply, lpTranslation_neg_left]
  rw [hh] at hc
  rw [fiberNumberTranslation_apply, map_smul, ← hc]
  rfl

/-- The exact electron section after moving a fixed field through the
translation and coherent displacement in the physical projection. -/
def conjugatedTrialFieldSection (g h : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → PhononNumberFormGraph) (x : Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace :=
  ordinaryFieldHalfMap (oneBosonTranslation x h) (F x) +
    fieldConjugationShift g (oneBosonTranslation x h) •
      numberDomainEmbedding (1 / 2) (by norm_num) (F x)

theorem fiberTrialNumberIntegrand_field
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g h : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → PhononNumberFormGraph) (x : Spatial.EuclideanSpace3) :
    ordinaryFieldHalfMap h (fiberTrialNumberIntegrand b P g F x) =
      fiberTrialIntegrand b P g (conjugatedTrialFieldSection g h F) x := by
  rw [fiberTrialNumberIntegrand, fiberNumberTranslation_field, fieldConjugation_half]
  rfl

theorem conjugatedTrialFieldSection_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g h : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    Integrable (conjugatedTrialFieldSection g h F) := by
  have haction := (ordinaryFieldHalfMap h).integrable_comp
    (fiberTrialNumberIntegrand_integrable b P g hF)
  have hphysical : Integrable
      (fiberTrialIntegrand b P g (conjugatedTrialFieldSection g h F)) := by
    simpa only [Function.comp_def, fiberTrialNumberIntegrand_field] using haction
  have hp : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.Bosons.BosonicFockSpace => (-p.1, p.2)) :=
    (continuous_neg.comp continuous_fst).prodMk continuous_snd
  have hcont := (Spatial.Bosons.weylUnitary g).symm.continuous.comp
    ((fiberTranslation_continuous b P).comp hp)
  dsimp only [Function.comp_def] at hcont
  have hm := hcont.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk hphysical.aestronglyMeasurable)
  have he (x : Spatial.EuclideanSpace3) :
      (Spatial.Bosons.weylUnitary g).symm (fiberTranslation b P (-x)
        (fiberTrialIntegrand b P g (conjugatedTrialFieldSection g h F) x)) =
      conjugatedTrialFieldSection g h F x := by
    rw [fiberTrialIntegrand, fiberTranslation_add]
    simp only [neg_add_cancel, fiberTranslation_zero, LinearIsometryEquiv.symm_apply_apply]
  have hm' : AEStronglyMeasurable (conjugatedTrialFieldSection g h F) volume := by
    simpa only [Function.comp_def, id_eq, he] using hm
  exact hphysical.norm.mono' hm' (Filter.Eventually.of_forall (fun x => by
    rw [fiberTrialIntegrand_norm]))

/-- Exact original ordinary-field action on the projected physical vector. -/
theorem fiberTrialNumberProjection_field
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g h : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    ordinaryFieldHalfMap h (fiberTrialNumberProjection b P g F) =
      fiberTrialProjection b P g (conjugatedTrialFieldSection g h F) := by
  rw [fiberTrialNumberProjection, ← (ordinaryFieldHalfMap h).integral_comp_comm
    (fiberTrialNumberIntegrand_integrable b P g hF)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fiberTrialNumberIntegrand_field b P g h F)

/-- Exact polarized cutoff interaction pairing in relative coordinates. -/
theorem fiberTrialNumberProjection_field_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g h : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) (hG : Integrable G) :
    ⟪numberDomainEmbedding (1 / 2) (by norm_num) (fiberTrialNumberProjection b P g F),
      ordinaryFieldHalfMap h (fiberTrialNumberProjection b P g G)⟫_ℂ =
      ∫ y, ∫ x, ⟪numberDomainEmbedding (1 / 2) (by norm_num) (F x),
        relativeFiberTranslation b P g y (conjugatedTrialFieldSection g h G (x + y))⟫_ℂ := by
  rw [fiberTrialNumberProjection_embedding b P g hF,
    fiberTrialNumberProjection_field b P g h hG]
  exact fiberTrialProjection_inner b P g
    ((numberDomainEmbedding (1 / 2) (by norm_num)).integrable_comp hF)
    (conjugatedTrialFieldSection_integrable b P g h hG)

/-- The same physical field pairing with the field placed on the left.
This is the orientation used to cancel the Pekar electron equation. -/
theorem fiberTrialNumberProjection_field_pairing_left
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g h : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) (hG : Integrable G) :
    ⟪numberDomainEmbedding (1 / 2) (by norm_num) (fiberTrialNumberProjection b P g F),
      ordinaryFieldHalfMap h (fiberTrialNumberProjection b P g G)⟫_ℂ =
      ∫ y, ∫ x, ⟪conjugatedTrialFieldSection g h F x,
        relativeFiberTranslation b P g y
          (numberDomainEmbedding (1 / 2) (by norm_num) (G (x + y)))⟫_ℂ := by
  have hs := Spatial.Bosons.ordinaryField_symmetric h
    (ordinaryFieldHalfInput h (fiberTrialNumberProjection b P g F))
    (ordinaryFieldHalfInput h (fiberTrialNumberProjection b P g G))
  change ⟪ordinaryFieldHalfMap h (fiberTrialNumberProjection b P g F),
      numberDomainEmbedding (1 / 2) (by norm_num) (fiberTrialNumberProjection b P g G)⟫_ℂ =
    ⟪numberDomainEmbedding (1 / 2) (by norm_num) (fiberTrialNumberProjection b P g F),
      ordinaryFieldHalfMap h (fiberTrialNumberProjection b P g G)⟫_ℂ at hs
  rw [← hs, fiberTrialNumberProjection_field b P g h hF,
    fiberTrialNumberProjection_embedding b P g hG]
  exact fiberTrialProjection_inner b P g
    (conjugatedTrialFieldSection_integrable b P g h hF)
    ((numberDomainEmbedding (1 / 2) (by norm_num)).integrable_comp hG)

end Spatial
