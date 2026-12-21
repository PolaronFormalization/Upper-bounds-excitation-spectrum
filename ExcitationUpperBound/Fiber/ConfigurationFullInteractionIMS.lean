import ExcitationUpperBound.Fiber.ConfigurationFullFieldSlices
import ExcitationUpperBound.Fiber.ConfigurationFockIMS
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact L2-smearing interaction localization on the ORIGINAL full-space
form domain. All electron integrability and native graph slices are derived. -/
theorem configurationPartition_full_annihilation_IMS
    (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (g : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let v := realConfigurationFormInput a ha hab hpa u
    let w := realConfigurationFormInput b hb hbb hpb u
    let A₀ := weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    A₀ v v+A₀ w w-A₀ u u=weightedFullAnnihilationForm (configurationPartitionWeight a b)
      (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
      (configurationPartitionWeight_bound a b hpart κ hinc)
      (configurationPartitionWeight_permutation a b hpa hpb) g u u := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let v := realConfigurationFormInput a ha hab hpa u
  let w := realConfigurationFormInput b hb hbb hpb u
  have hv := originalNumberGraphFamily_localization_ae a ha hab hpa u
  have hw := originalNumberGraphFamily_localization_ae b hb hbb hpb u
  have hSv := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g v
  have hSw := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g w
  have hSu := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u
  have hSR := weightedFullAnnihilationForm_slices (configurationPartitionWeight a b)
    (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
    (configurationPartitionWeight_bound a b hpart κ hinc)
    (configurationPartitionWeight_permutation a b hpa hpb) g u
  let F := fun (t : Spatial.Bosons.FreeFormDomain) (x : Spatial.EuclideanSpace3) =>
    ⟪numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily t x),
      configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
        (lpTranslation 2 x g) (originalNumberGraphFamily t x)⟫_ℂ
  let H := fun x : Spatial.EuclideanSpace3 =>
    ⟪numberDomainEmbedding (1/2) (by norm_num) (originalNumberGraphFamily u x),
      configurationWeightedAnnihilationHalfMap (configurationPartitionWeight a b)
        (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
        (configurationPartitionWeight_bound a b hpart κ hinc)
        (configurationPartitionWeight_permutation a b hpa hpb) (lpTranslation 2 x g) (originalNumberGraphFamily u x)⟫_ℂ
  have hAdd : Integrable (fun x => F v x+F w x) volume := hSv.1.add hSw.1
  have hSum : (∫ x, F v x)+(∫ x, F w x)=∫ x, F v x+F w x :=
    (integral_add hSv.1 hSw.1).symm
  have hSub : (∫ x, F v x+F w x)-(∫ x, F u x)=∫ x, (F v x+F w x)-F u x :=
    (integral_sub hAdd hSu.1).symm
  dsimp only
  rw [hSv.2,hSw.2,hSu.2,hSR.2]
  change (∫ x, F v x)+(∫ x, F w x)-(∫ x, F u x)=∫ x, H x
  rw [hSum,hSub]
  apply integral_congr_ae
  filter_upwards [hv,hw] with x hx hy
  dsimp only [F,H]
  rw [hx,hy]
  exact configurationPartition_fock_annihilation_IMS a b ha hb hpart hpa hpb κ hκ hinc
    (lpTranslation 2 x g) (originalNumberGraphFamily u x)

end Spatial.Analysis
