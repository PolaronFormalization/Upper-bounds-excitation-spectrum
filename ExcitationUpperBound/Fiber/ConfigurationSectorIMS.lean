import ExcitationUpperBound.Fiber.ConfigurationSectorDressing
import ExcitationUpperBound.Fiber.ConfigurationSectorWeightLinearity
import ExcitationUpperBound.Fiber.ConfigurationDressingWeights
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationPartition_sector_IMS
    (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (κ : ℝ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (g : Spatial.Bosons.OneBoson) (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let Ma := realConfigurationSectorMultiplier a ha hab hpa
    let Mb := realConfigurationSectorMultiplier b hb hbb hpb
    let A₀ := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    Ma n (A₀ n (Ma (n+1) u))+Mb n (A₀ n (Mb (n+1) u))-A₀ n u=
      configurationWeightedSectorAnnihilation (configurationPartitionWeight a b)
        (configurationPartitionWeight_measurable a b ha hb)
        (configurationPartitionWeight_bound a b hpart κ hinc)
        (configurationPartitionWeight_permutation a b hpa hpb) g n u := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let Ma := realConfigurationSectorMultiplier a ha hab hpa
  let Mb := realConfigurationSectorMultiplier b hb hbb hpb
  let A₀ := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let R := configurationPartitionWeight a b
  let hR := configurationPartitionWeight_measurable a b ha hb
  let bR := configurationPartitionWeight_bound a b hpart κ hinc
  let pR := configurationPartitionWeight_permutation a b hpa hpb
  let AR := configurationWeightedSectorAnnihilation R hR bR pR g
  let mA := configurationDressingWeight a
  let mB := configurationDressingWeight b
  let hA := configurationDressingWeight_measurable a ha
  let hB := configurationDressingWeight_measurable b hb
  let bA := configurationDressingWeight_bound a hab
  let bB := configurationDressingWeight_bound b hbb
  let pA := configurationDressingWeight_permutation a hpa
  let pB := configurationDressingWeight_permutation b hpb
  let AA := configurationWeightedSectorAnnihilation mA hA bA pA g
  let AB := configurationWeightedSectorAnnihilation mB hB bB pB g
  let mS := fun n K => R n K+1
  have hS (n : ℕ) : Measurable (mS n) := (hR n).add measurable_const
  have bS (n : ℕ) : ∀ᵐ K ∂sectorMeasure (n+1), ‖mS n K‖ ≤ κ/2+1 := by
    filter_upwards [bR n] with K hK
    exact (norm_add_le (R n K) 1).trans (by simpa only [norm_one] using add_le_add hK le_rfl)
  have pS (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Spatial.Bosons.Coordinates (n+1)) :
      mS n (coordinatePermutation (n+1) (extendSpectator n τ) K)=mS n K := by
    dsimp only [mS]
    exact congrArg (fun z : ℂ => z+1) (pR n τ K)
  have hsum₁ := configurationWeightedSectorAnnihilation_weight_add R unitConfigurationWeight mS hR
    unitConfigurationWeight_measurable hS (κ/2) 1 (κ/2+1) bR unitConfigurationWeight_bound bS
    pR unitConfigurationWeight_permutation pS (fun _ _ => rfl) g n u
  have hsum₂ := configurationWeightedSectorAnnihilation_weight_add mA mB mS hA hB hS 1 1 (κ/2+1)
    bA bB bS pA pB pS (configurationPartitionWeight_decomposition a b) g n u
  have hsum : AR n u+A₀ n u=AA n u+AB n u := hsum₁.symm.trans hsum₂
  have hMa : Ma n (A₀ n (Ma (n+1) u))=AA n u :=
    configurationSectorAnnihilation_dressing a ha hab hpa mA hA 1 bA pA (fun _ _ => rfl) g n u
  have hMb : Mb n (A₀ n (Mb (n+1) u))=AB n u :=
    configurationSectorAnnihilation_dressing b hb hbb hpb mB hB 1 bB pB (fun _ _ => rfl) g n u
  change Ma n (A₀ n (Ma (n+1) u))+Mb n (A₀ n (Mb (n+1) u))-A₀ n u=AR n u
  rw [hMa,hMb]
  exact sub_eq_iff_eq_add.mpr hsum.symm

end Spatial.Analysis
