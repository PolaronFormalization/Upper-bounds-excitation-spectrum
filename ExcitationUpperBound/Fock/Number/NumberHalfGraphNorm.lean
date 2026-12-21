import StrongCoupling.Spatial.Fock.NumberConjugation
import StrongCoupling.Spatial.Occupation.OccupationActions
noncomputable section
namespace Spatial.Bosons

/-- The actual unshifted number-half energy on the original complete graph. -/
theorem numberHalfMap_norm_sq (u : PhononNumberFormGraph) :
    ‖numberHalfMap u‖ ^ 2 = ∑' n : ℕ, (n : ℝ) *
      ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 := by
  have h := Spatial.Bosons.numberPower_norm_sq Spatial.Bosons.Sector (1 / 2) (by norm_num) (numberHalfWeightedInput u)
  change ‖numberHalfMap u‖ ^ 2 = ∑' n : ℕ, ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
    ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 at h
  calc
    _ = _ := h
    _ = _ := tsum_congr (fun n => by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg n)])

/-- Exact source (N+1)-half norm, with no additional numerical factor. -/
theorem numberHalfGraph_norm_sq (u : PhononNumberFormGraph) :
    ‖u‖ ^ 2 = ‖numberDomainEmbedding (1 / 2) (by norm_num) u‖ ^ 2 +
      ‖numberHalfMap u‖ ^ 2 := by
  have hm : Summable (fun n : ℕ => ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2) :=
    (Spatial.Analysis.memℓp_two_iff_sq _).mp
      (numberDomainEmbedding (1 / 2) (by norm_num) u).property
  have hn : Summable (fun n : ℕ => (n : ℝ) *
      ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2) :=
    (phononNumberHalf_domain_iff _).mp (numberHalfWeightedInput u).property
  have h := phononNumberFormGraph_norm_sq u
  have hv : (show Spatial.Bosons.BosonicFockSpace from
      (show (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1 / 2) (by norm_num)).domain from u)) =
      numberDomainEmbedding (1 / 2) (by norm_num) u :=
    (numberDomainEmbedding_apply (1 / 2) (by norm_num) u).symm
  rw [hv] at h
  calc
    _ = ∑' n : ℕ, ((n : ℝ) + 1) *
        ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 := h
    _ = ∑' n : ℕ, (‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 +
        (n : ℝ) * ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2) :=
      tsum_congr (fun _ => by ring)
    _ = _ := hm.tsum_add hn
    _ = _ := by rw [← Spatial.Analysis.lp_norm_sq, ← numberHalfMap_norm_sq]

end Spatial.Bosons
