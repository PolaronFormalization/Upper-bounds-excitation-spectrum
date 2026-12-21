import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierWeightedNorms
import StrongCoupling.Spatial.Analysis.L2Quotient

/-! Actual weighted Fourier classes and their comparison with the existing
weak Sobolev graph norm. Membership is constructed from the proved moment
criterion; it is not an additional regularity assumption.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Spatial.Analysis

lemma memLp_sobolevWeightedFourier_of_graph {m : ℕ} (g : SobolevWeakSpace m) :
    MemLp (sobolevWeightedFourier m (g.val (SobolevMultiIndex.zero m))) 2 volume :=
  (exists_sobolevWeakSpace_iff_weightedFourier m
    (g.val (SobolevMultiIndex.zero m))).mp ⟨g, rfl⟩

/-- The actual weighted `L²` class on the original physical Fourier space. -/
def sobolevWeightedFourierClass {m : ℕ} (g : SobolevWeakSpace m) : Spatial.OnePhonon :=
  (memLp_sobolevWeightedFourier_of_graph g).toLp
    (sobolevWeightedFourier m (g.val (SobolevMultiIndex.zero m)))

lemma sobolevWeightedFourierClass_ae {m : ℕ} (g : SobolevWeakSpace m) :
    sobolevWeightedFourierClass g =ᵐ[volume]
      sobolevWeightedFourier m (g.val (SobolevMultiIndex.zero m)) :=
  (memLp_sobolevWeightedFourier_of_graph g).coeFn_toLp

lemma sobolevWeightedFourierClass_norm_sq {m : ℕ} (g : SobolevWeakSpace m) :
    ‖sobolevWeightedFourierClass g‖ ^ 2 =
      ∫ k, ‖sobolevWeightedFourier m (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2 ∂volume := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [sobolevWeightedFourierClass_ae g] with k hk
  rw [hk]

lemma integrable_sq_sobolevWeightedFourier {m : ℕ} (g : SobolevWeakSpace m) :
    Integrable (fun k => ‖sobolevWeightedFourier m
      (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_sobolevWeightedFourier m _)).mp
      (memLp_sobolevWeightedFourier_of_graph g)

lemma memLp_sobolevCoordinateMoment_of_graph {m : ℕ} (g : SobolevWeakSpace m)
    (β : SobolevMultiIndex m) :
    MemLp (fun k => (sobolevCoordinateMonomial β k : ℂ) *
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k) 2 volume :=
  (memLp_sobolevWeightedFourier_iff m _).mp (memLp_sobolevWeightedFourier_of_graph g) β

lemma integrable_sq_sobolevCoordinateMoment {m : ℕ} (g : SobolevWeakSpace m)
    (β : SobolevMultiIndex m) :
    Integrable (fun k => ‖(sobolevCoordinateMonomial β k : ℂ) *
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_sobolevCoordinateMoment β _)).mp
      (memLp_sobolevCoordinateMoment_of_graph g β)

/-- The phase-free coordinate moment has the squared norm of its actual weak derivative. -/
lemma integral_sq_sobolevCoordinateMoment {m : ℕ} (g : SobolevWeakSpace m)
    (β : SobolevMultiIndex m) :
    (∫ k, ‖(sobolevCoordinateMonomial β k : ℂ) *
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2 ∂volume) =
        ‖g.val β‖ ^ 2 := by
  calc
    _ = ∫ k, ‖physicalFourierUnitary (g.val β) k‖ ^ 2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [sobolevWeakSpace_fourier_ae g β] with k hk
      rw [hk, norm_mul, norm_mul, norm_sobolevFourierMonomial]
    _ = ‖physicalFourierUnitary (g.val β)‖ ^ 2 := (l2_norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by rw [LinearIsometryEquiv.norm_map]

lemma integrable_sobolevCoordinateMomentSum {m : ℕ} (g : SobolevWeakSpace m) :
    Integrable (fun k => ∑ β : SobolevMultiIndex m,
      ‖(sobolevCoordinateMonomial β k : ℂ) *
        physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2) volume :=
  integrable_finsetSum Finset.univ (fun β _ => integrable_sq_sobolevCoordinateMoment g β)

/-- Integrating the finite moment sum gives precisely the original Hilbert graph norm. -/
lemma integral_sobolevCoordinateMomentSum {m : ℕ} (g : SobolevWeakSpace m) :
    (∫ k, ∑ β : SobolevMultiIndex m,
      ‖(sobolevCoordinateMonomial β k : ℂ) *
        physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2 ∂volume) =
      ‖g‖ ^ 2 := by
  rw [integral_finsetSum Finset.univ (fun β _ => integrable_sq_sobolevCoordinateMoment g β)]
  simp_rw [integral_sq_sobolevCoordinateMoment]
  exact (sobolevWeakSpace_norm_sq m g).symm

/-- One admitted-order weighted norm controls the actual Sobolev graph norm. -/
theorem sobolev_norm_sq_le_weightedFourierClass {m : ℕ} (g : SobolevWeakSpace m) :
    ‖g‖ ^ 2 ≤ (Fintype.card (SobolevMultiIndex m) : ℝ) *
      ‖sobolevWeightedFourierClass g‖ ^ 2 := by
  rw [← integral_sobolevCoordinateMomentSum g, sobolevWeightedFourierClass_norm_sq,
    ← integral_const_mul]
  apply integral_mono (integrable_sobolevCoordinateMomentSum g)
    ((integrable_sq_sobolevWeightedFourier g).const_mul _)
  intro k
  calc
    _ ≤ ∑ _β : SobolevMultiIndex m,
        ‖sobolevWeightedFourier m (g.val (SobolevMultiIndex.zero m)) k‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro β _
      exact pow_le_pow_left₀ (norm_nonneg _)
        (sobolevCoordinateMoment_norm_le_weighted β _ k) 2
    _ = _ := by simp

/-- The reverse comparison has the explicit constant `4^m`, including order zero. -/
theorem weightedFourierClass_norm_sq_le_sobolev {m : ℕ} (g : SobolevWeakSpace m) :
    ‖sobolevWeightedFourierClass g‖ ^ 2 ≤ (4 : ℝ) ^ m * ‖g‖ ^ 2 := by
  rw [sobolevWeightedFourierClass_norm_sq, ← integral_sobolevCoordinateMomentSum g,
    ← integral_const_mul]
  exact integral_mono (integrable_sq_sobolevWeightedFourier g)
    ((integrable_sobolevCoordinateMomentSum g).const_mul _)
    (sobolevWeightedFourier_norm_sq_le_sum m _)

end Spatial.Analysis
