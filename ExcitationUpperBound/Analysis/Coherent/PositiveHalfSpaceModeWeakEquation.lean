import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModePotential
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeLaplacian
import ExcitationUpperBound.Pekar.UnitChoquardEquation

/-! The actual coordinate translation modes satisfy the normalized L₊ weak
equation. It is derived by differentiating the proved unit-Q equation. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma unit_potential_differentiable : Differentiable ℝ pekarUnitChoquardPotential := by
  have hc := coulombPotential_contDiff_of_sobolev unitChoquardSquareDensity
    unitChoquardSquareDensity_integrable unitChoquardSquareDensity_memLp_three
  rw [unitChoquardSquareDensity_potential] at hc
  exact hc.differentiable (by norm_num)

lemma pekarUnitChoquard_differentiated_equation (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    -spatialClassicalLaplacian (fun y => fderiv ℝ pekarUnitChoquardRepresentative y
      (momentumAxis j)) x + fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) =
      pekarUnitChoquardPotential x * fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) -
        (2 : ℂ) * (pekarUnitLinearizedCoulomb
          (positiveHalfSpaceModeSobolev (momentumAxis j)) x * pekarUnitChoquardRepresentative x) := by
  have hLap : ContDiff ℝ ∞ (spatialClassicalLaplacian pekarUnitChoquardRepresentative) :=
    ContDiff.sum (fun k _ => pekarUnitChoquard_word_contDiff [k, k])
  have hQ := ((pekarUnitChoquardRepresentative_contDiff.differentiable (by simp)) x).hasFDerivAt
  have hleft := (((hLap.differentiable (by simp)) x).hasFDerivAt.neg).add hQ
  have hright := (unit_potential_differentiable x).hasFDerivAt.mul hQ
  have heq : (fun y => -spatialClassicalLaplacian pekarUnitChoquardRepresentative y +
      pekarUnitChoquardRepresentative y) =
      (fun y => pekarUnitChoquardPotential y * pekarUnitChoquardRepresentative y) := by
    funext y
    exact pekarUnitChoquard_classical_equation y
  have hL := hleft.fderiv
  have hR := hright.fderiv
  change fderiv ℝ (fun y => -spatialClassicalLaplacian pekarUnitChoquardRepresentative y +
    pekarUnitChoquardRepresentative y) x = _ at hL
  change fderiv ℝ (fun y => pekarUnitChoquardPotential y *
    pekarUnitChoquardRepresentative y) x = _ at hR
  have hd := congrArg (fun F : Spatial.EuclideanSpace3 → ℂ => fderiv ℝ F x (momentumAxis j)) heq
  rw [hL, hR] at hd
  change -fderiv ℝ (spatialClassicalLaplacian pekarUnitChoquardRepresentative) x (momentumAxis j) +
    fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) =
      pekarUnitChoquardPotential x * fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) +
      pekarUnitChoquardRepresentative x * fderiv ℝ pekarUnitChoquardPotential x (momentumAxis j) at hd
  rw [pekarUnitChoquard_laplacian_directional_comm,
    pekarUnitChoquardPotential_directional_axis] at hd
  linear_combination hd

theorem positiveHalfSpaceMode_axis_weak_equation (j : Fin 3) :
    WeakLaplacianEquation 1
      ((positiveHalfSpaceModeSobolev (momentumAxis j)).val (SobolevMultiIndex.zero 1))
      (pekarUnitLinearizedSource (positiveHalfSpaceModeSobolev (momentumAxis j))) := by
  let h := positiveHalfSpaceModeSobolev (momentumAxis j)
  let P : Spatial.EuclideanSpace3 → ℂ := fun x =>
    fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j)
  let F : Spatial.EuclideanSpace3 → ℂ := fun x => pekarUnitChoquardPotential x * P x -
    (2 : ℂ) * (pekarUnitLinearizedCoulomb h x * pekarUnitChoquardRepresentative x)
  have hP : ContDiff ℝ ∞ P := pekarUnitChoquard_word_contDiff [j]
  have hu : (-h.val (SobolevMultiIndex.zero 1)) =ᵐ[volume] P := by
    filter_upwards [Lp.coeFn_neg (h.val (SobolevMultiIndex.zero 1)),
      positiveHalfSpaceModeSobolev_zeroth_ae (momentumAxis j)] with x hn hx
    rw [hn]
    simp only [Pi.neg_apply]
    rw [hx]
    exact neg_neg _
  have hf : (-pekarUnitLinearizedSource h) =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_neg (pekarUnitLinearizedSource h), pekarUnitLinearizedSource_ae h,
      positiveHalfSpaceModeSobolev_zeroth_ae (momentumAxis j)] with x hn hs hx
    rw [hn]
    simp only [Pi.neg_apply]
    rw [hs, hx]
    dsimp only [F, P]
    ring
  have hw := weakLaplacianEquation_of_classical 1 (-h.val (SobolevMultiIndex.zero 1))
    (-pekarUnitLinearizedSource h) P F hP hu hf (fun x => by
      simpa only [Complex.ofReal_one, one_mul] using pekarUnitChoquard_differentiated_equation j x)
  intro φ
  have ht := hw φ
  simp only [inner_neg_left] at ht
  exact neg_inj.mp ht

end Spatial.Analysis
