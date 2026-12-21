import ExcitationUpperBound.Fiber.ConfigurationSectorIMS
import ExcitationUpperBound.Analysis.RealConfigurationPhononFormGraphs
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationPartition_fock_annihilation_IMS
    (a b : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let v := realConfigurationPhononFormInput a ha hab hpa u
    let w := realConfigurationPhononFormInput b hb hbb hpb u
    let A₀ := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    let AR := configurationWeightedAnnihilationHalfMap (configurationPartitionWeight a b)
      (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
      (configurationPartitionWeight_bound a b hpart κ hinc)
      (configurationPartitionWeight_permutation a b hpa hpb) g
    ⟪numberDomainEmbedding (1/2) (by norm_num) v,A₀ v⟫_ℂ+
      ⟪numberDomainEmbedding (1/2) (by norm_num) w,A₀ w⟫_ℂ-
      ⟪numberDomainEmbedding (1/2) (by norm_num) u,A₀ u⟫_ℂ=
      ⟪numberDomainEmbedding (1/2) (by norm_num) u,AR u⟫_ℂ := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let Ma := realConfigurationSectorMultiplier a ha hab hpa
  let Mb := realConfigurationSectorMultiplier b hb hbb hpb
  let v := realConfigurationPhononFormInput a ha hab hpa u
  let w := realConfigurationPhononFormInput b hb hbb hpb u
  let u₀ := numberDomainEmbedding (1/2) (by norm_num) u
  let v₀ := numberDomainEmbedding (1/2) (by norm_num) v
  let w₀ := numberDomainEmbedding (1/2) (by norm_num) w
  let A₀ := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let R := configurationPartitionWeight a b
  let hR := configurationPartitionWeight_measurable a b ha hb
  let bR := configurationPartitionWeight_bound a b hpart κ hinc
  let pR := configurationPartitionWeight_permutation a b hpa hpb
  let AR := configurationWeightedAnnihilationHalfMap R hR (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2)) bR pR g
  let A₀s := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let ARs := configurationWeightedSectorAnnihilation R hR bR pR g
  have hv (n : ℕ) : v₀ n=Ma n (u₀ n) := by
    have he := congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z n) (realConfigurationPhononFormInput_embedding a ha hab hpa u)
    exact he.trans (realConfigurationMultiplier_sector a ha hab hpa u₀ n)
  have hw (n : ℕ) : w₀ n=Mb n (u₀ n) := by
    have he := congrArg (fun z : Spatial.Bosons.BosonicFockSpace => z n) (realConfigurationPhononFormInput_embedding b hb hbb hpb u)
    exact he.trans (realConfigurationMultiplier_sector b hb hbb hpb u₀ n)
  have hAv (n : ℕ) : A₀ v n=A₀s n (Ma (n+1) (u₀ (n+1))) := by
    have he := configurationWeightedAnnihilationHalfMap_sector unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1) g v n
    exact he.trans (congrArg (A₀s n) (hv (n+1)))
  have hAw (n : ℕ) : A₀ w n=A₀s n (Mb (n+1) (u₀ (n+1))) := by
    have he := configurationWeightedAnnihilationHalfMap_sector unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1) g w n
    exact he.trans (congrArg (A₀s n) (hw (n+1)))
  have hAu (n : ℕ) : A₀ u n=A₀s n (u₀ (n+1)) :=
    configurationWeightedAnnihilationHalfMap_sector unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1) g u n
  have hAR (n : ℕ) : AR u n=ARs n (u₀ (n+1)) :=
    configurationWeightedAnnihilationHalfMap_sector R hR bR pR (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2)) g u n
  have hsector (n : ℕ) : ⟪v₀ n,A₀ v n⟫_ℂ+⟪w₀ n,A₀ w n⟫_ℂ-⟪u₀ n,A₀ u n⟫_ℂ=⟪u₀ n,AR u n⟫_ℂ := by
    rw [hv,hw,hAv,hAw,hAu,hAR,realConfigurationSectorMultiplier_pairing,
      realConfigurationSectorMultiplier_pairing,←inner_add_right,←inner_sub_right]
    exact congrArg (fun z : Spatial.Bosons.Sector n => ⟪u₀ n,z⟫_ℂ)
      (configurationPartition_sector_IMS a b ha hb hpart hpa hpb κ hinc g n (u₀ (n+1)))
  change ⟪v₀,A₀ v⟫_ℂ+⟪w₀,A₀ w⟫_ℂ-⟪u₀,A₀ u⟫_ℂ=⟪u₀,AR u⟫_ℂ
  rw [lp.inner_eq_tsum (𝕜 := ℂ),lp.inner_eq_tsum (𝕜 := ℂ),lp.inner_eq_tsum (𝕜 := ℂ),lp.inner_eq_tsum (𝕜 := ℂ)]
  have hs₁ := lp.summable_inner (𝕜 := ℂ) v₀ (A₀ v)
  have hs₂ := lp.summable_inner (𝕜 := ℂ) w₀ (A₀ w)
  have hs₀ := lp.summable_inner (𝕜 := ℂ) u₀ (A₀ u)
  calc
    _ = ∑' n, (⟪v₀ n,A₀ v n⟫_ℂ+⟪w₀ n,A₀ w n⟫_ℂ-⟪u₀ n,A₀ u n⟫_ℂ) := by
      rw [(hs₁.add hs₂).tsum_sub hs₀,hs₁.tsum_add hs₂]
    _ = _ := tsum_congr hsector

end Spatial.Analysis
