import ExcitationUpperBound.Analysis.Gaussian.CubicalAverages
import ExcitationUpperBound.Analysis.Translation.TranslatedSobolevCubePoincare
import StrongCoupling.Spatial.Analysis.L2Quotient

/-! The exact squared approximation error on the outer cube. The averaging
operator still takes values in global OnePhonon; the error is restricted to
the partitioned region, as required for local compactness. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

/-- Summing the actual translated H¹ inequalities over the genuine half-open
partition gives the source's `(3/2) mesh²` restricted error estimate. -/
theorem cubicalAverages_approximation_sq (g : SobolevWeakSpace 1)
    (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    (∫ x in {x : Spatial.EuclideanSpace3 | ∀ j : Fin 3, x j ∈ Ico a b},
      ‖g.val (SobolevMultiIndex.zero 1) x -
        cubicalAverages a b N hab hN (g.val (SobolevMultiIndex.zero 1)) x‖ ^ 2) ≤
      (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 *
        (∫ x in {x : Spatial.EuclideanSpace3 | ∀ j : Fin 3, x j ∈ Ico a b},
          ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2) := by
  classical
  let u := g.val (SobolevMultiIndex.zero 1)
  let v := cubicalAverages a b N hab hN u
  let E : Spatial.EuclideanSpace3 → ℝ := fun x => ‖u x - v x‖ ^ 2
  let G : Spatial.EuclideanSpace3 → ℝ := fun x =>
    ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2
  have hE : Integrable E volume := by
    have hm : MemLp (fun x : Spatial.EuclideanSpace3 => u x - v x) 2 volume :=
      (Lp.memLp u).sub (Lp.memLp v)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hG : Integrable G volume := by
    apply integrable_finsetSum Finset.univ
    intro j _
    have hm : MemLp (g.val (sobolevFirstIndex j)) 2 volume := Lp.memLp _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hcell (i : Fin 3 → Fin N) :
      (∫ x in cubicalCell a b N i, E x) ≤
        (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 * (∫ x in cubicalCell a b N i, G x) := by
    let C := cubicalCell a b N i
    let D := translatedCoordinateCube (cubicalLowerCorner a b N i) (cubicalMesh a b N)
    have hae : C =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] D :=
      cubicalCell_ae_eq_closed a b N i
    have hmass : (volume : Measure Spatial.EuclideanSpace3).real C =
        (volume : Measure Spatial.EuclideanSpace3).real D := by
      exact congrArg ENNReal.toReal (measure_congr hae)
    have hmean : (∫ x in C, u x) = ∫ x in D, u x := setIntegral_congr_set hae
    have hcenter : (∫ x in C, ‖u x -
        ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • (∫ y in C, u y)‖^2) =
        ∫ x in D, ‖u x -
          ((volume : Measure Spatial.EuclideanSpace3).real D)⁻¹ • (∫ y in D, u y)‖^2 := by
      rw [hmass, hmean]
      exact setIntegral_congr_set hae
    have hmeanAE : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3).restrict C,
        v x = ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • (∫ y in C, u y) := by
      have hp := ae_restrict_of_ae (s := C) (cubicalAverages_ae_cell a b N hab hN u i)
      filter_upwards [hp, ae_restrict_mem (measurableSet_cubicalCell a b N i)] with x hx hxi
      exact hx hxi
    calc
      (∫ x in C, E x) = ∫ x in C, ‖u x -
          ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • (∫ y in C, u y)‖^2 := by
        apply integral_congr_ae
        filter_upwards [hmeanAE] with x hx
        change ‖u x - v x‖^2 = _
        rw [hx]
      _ = ∫ x in D, ‖u x -
          ((volume : Measure Spatial.EuclideanSpace3).real D)⁻¹ • (∫ y in D, u y)‖^2 := hcenter
      _ ≤ (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 * (∫ x in D, G x) :=
        sobolev_translated_cube_poincare g (cubicalLowerCorner a b N i)
          (cubicalMesh a b N) (cubicalMesh_pos a b N hab hN)
      _ = (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 * (∫ x in C, G x) := by
        rw [setIntegral_congr_set hae]
  have hsumE : (∫ x in {x : Spatial.EuclideanSpace3 | ∀ j : Fin 3, x j ∈ Ico a b}, E x) =
      ∑ i : Fin 3 → Fin N, ∫ x in cubicalCell a b N i, E x := by
    rw [← iUnion_cubicalCell a b N hab hN]
    exact integral_iUnion_fintype (fun i => measurableSet_cubicalCell a b N i)
      (pairwise_disjoint_cubicalCell a b N hab hN) (fun _ => hE.integrableOn)
  have hsumG : (∫ x in {x : Spatial.EuclideanSpace3 | ∀ j : Fin 3, x j ∈ Ico a b}, G x) =
      ∑ i : Fin 3 → Fin N, ∫ x in cubicalCell a b N i, G x := by
    rw [← iUnion_cubicalCell a b N hab hN]
    exact integral_iUnion_fintype (fun i => measurableSet_cubicalCell a b N i)
      (pairwise_disjoint_cubicalCell a b N hab hN) (fun _ => hG.integrableOn)
  change (∫ x in {x : Spatial.EuclideanSpace3 | ∀ j : Fin 3, x j ∈ Ico a b}, E x) ≤
    (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 *
      (∫ x in {x : Spatial.EuclideanSpace3 | ∀ j : Fin 3, x j ∈ Ico a b}, G x)
  rw [hsumE, hsumG, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hcell i)

end Spatial.Analysis
