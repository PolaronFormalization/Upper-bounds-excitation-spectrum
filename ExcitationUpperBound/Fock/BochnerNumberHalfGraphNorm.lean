import ExcitationUpperBound.Fock.Number.NumberHalfGraphNorm
import ExcitationUpperBound.Analysis.BochnerDiagonalGraphs
import StrongCoupling.Spatial.Fock.Amplification
noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem bochnerNumberHalfGraph (G : Lp PhononNumberFormGraph 2 μ) :
    ((numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G,
      numberHalfMap.compLpL 2 μ G) ∈ (bochnerNumberPower μ Spatial.Bosons.Sector (1 / 2)).graph := by
  apply (bochnerDiagonal_graph_iff_ae μ Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1 / 2)) _ _).mpr
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLp G,
    numberHalfMap.coeFn_compLp G] with x he hn
  change ((numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G) x = _ at he
  change (numberHalfMap.compLpL 2 μ G) x = _ at hn
  rw [he, hn]
  exact (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2)).mem_graph_iff.mpr ⟨numberHalfWeightedInput (G x), rfl, rfl⟩

theorem bochnerNumberHalfGraph_norm_sq (G : Lp PhononNumberFormGraph 2 μ) :
    ‖G‖ ^ 2 = ‖(numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G‖ ^ 2 +
      ‖numberHalfMap.compLpL 2 μ G‖ ^ 2 := by
  let U := (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G
  let V := numberHalfMap.compLpL 2 μ G
  have hU : Integrable (fun x => ‖U x‖ ^ 2) μ :=
    (Lp.memLp U).integrable_norm_pow (p := 2) (by norm_num)
  have hV : Integrable (fun x => ‖V x‖ ^ 2) μ :=
    (Lp.memLp V).integrable_norm_pow (p := 2) (by norm_num)
  change ‖G‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2
  rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ), Spatial.Analysis.l2_norm_sq (𝕜 := ℂ) U,
    Spatial.Analysis.l2_norm_sq (𝕜 := ℂ) V, ← integral_add hU hV]
  apply integral_congr_ae
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLp G,
    numberHalfMap.coeFn_compLp G] with x he hn
  change U x = numberDomainEmbedding (1 / 2) (by norm_num) (G x) at he
  change V x = numberHalfMap (G x) at hn
  rw [he, hn]
  exact numberHalfGraph_norm_sq (G x)

end Spatial.Bosons
