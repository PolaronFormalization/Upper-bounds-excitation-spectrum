import ExcitationUpperBound.Fock.ConstantWeylNumberGraphFamily
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import ExcitationUpperBound.Fock.Weyl.WeylNumberForms
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

local notation "A" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "V" => weightedFullAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Actual original annihilation kernel on the canonical form-state slices. -/
theorem unitTranslatedAnnihilation_original_ae (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    A g (freeFormNumberMap u) =ᵐ[volume]
      (fun x => ordinaryAnnihilationHalfMap (lpTranslation 2 x g) (originalNumberGraphFamily u x)) := by
  have hg : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => lpTranslation 2 x g) volume :=
    ((continuous_lpTranslation 2 (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖lpTranslation 2 x g‖ ≤ ‖g‖ :=
    Eventually.of_forall (fun x => ((lpTranslation 2 x).norm_map g).le)
  have h := configurationWeightedFullAnnihilation_ae unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (fun x => lpTranslation 2 x g) hg hb (freeFormNumberMap u)
  change A g (freeFormNumberMap u) =ᵐ[volume]
    (fun x => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation
      (lpTranslation 2 x g) (originalNumberGraphFamily u x)) at h
  filter_upwards [h] with x hx
  rw [hx, unitConfigurationAnnihilationHalfMap_apply]
  rfl

/-- Literal finite-smearing Weyl computation on the original full form
state, before any ultraviolet limit or Pekar-field specialization. -/
theorem unitFullAnnihilationForm_weyl (f g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    V g (constantWeylFormInput f u) (constantWeylFormInput f u) = V g u u +
      ∫ x : Spatial.EuclideanSpace3, inner ℂ (lpTranslation 2 x g) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  let v := constantWeylFormInput f u
  have hiw := L2.integrable_inner (𝕜 := ℂ) v.val (A g (freeFormNumberMap v))
  have hiu := L2.integrable_inner (𝕜 := ℂ) u.val (A g (freeFormNumberMap u))
  have he : (fun x => inner ℂ (v.val x) (A g (freeFormNumberMap v) x) -
      inner ℂ (u.val x) (A g (freeFormNumberMap u) x)) =ᵐ[volume]
      (fun x => inner ℂ (lpTranslation 2 x g) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [unitTranslatedAnnihilation_original_ae g v,
      unitTranslatedAnnihilation_original_ae g u, originalNumberGraphFamily_weyl_ae f u,
      originalNumberGraphFamily_embedding_ae u,
      fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u.val] with x hv hu hW hE hval
    change inner ℂ ((fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val) x)
      (A g (freeFormNumberMap v) x) - inner ℂ (u.val x) (A g (freeFormNumberMap u) x) = _
    have hin : inner ℂ (u.val x) (u.val x) = ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u.val x)
    rw [hval, hv, hW, weylWeightedMap_annihilation_intertwine, LinearIsometryEquiv.inner_map_map,
      inner_add_right, inner_smul_right, hE, hu, hin]
    ring
  have h := integral_congr_ae he
  rw [integral_sub hiw hiu] at h
  rw [weightedFullAnnihilationForm_apply, weightedFullAnnihilationForm_apply,
    freeFormDomainInclusion_apply, freeFormDomainInclusion_apply, L2.inner_def, L2.inner_def]
  change (∫ x, inner ℂ (v.val x) (A g (freeFormNumberMap v) x)) = _
  linear_combination h

end Spatial.Analysis
