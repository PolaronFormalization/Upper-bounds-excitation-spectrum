import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundSource
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundAlgebra
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormExact

/-! The compact positive half-space ground-state identity. All source terms
are integrated only after absolute integrability has been established. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

private theorem positiveHalfSpaceGround_tested_source
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      positiveHalfSpaceGroundSquareFunction n φ x *
        pekarBarrierLaplacian
          (fun y => (positiveHalfSpaceModeRepresentative n y).re) x) =
      (∫ x in positiveNormalHalfSpace n,
        (1 - (pekarUnitChoquardPotential x).re) * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        positiveHalfSpaceGroundSquareFunction n φ x *
          (∫ y in positiveNormalHalfSpace n,
            positiveHalfSpaceModeKernel n x y *
              (positiveHalfSpaceModeRepresentative n y).re)) := by
  let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (positiveHalfSpaceModeRepresentative n x).re
  let q := positiveHalfSpaceGroundSquareFunction n φ
  let V : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (pekarUnitChoquardPotential x).re
  let K : Spatial.EuclideanSpace3 → ℝ := fun x =>
    ∫ y in positiveNormalHalfSpace n,
      positiveHalfSpaceModeKernel n x y * p y
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  have hq : Continuous q :=
    (positiveHalfSpaceGroundSquareFunction_smooth n φ).continuous
  have hqs : HasCompactSupport q := positiveHalfSpaceGroundSquareFunction_compact n φ
  have hV : Continuous V :=
    Complex.continuous_re.comp pekarUnitChoquardPotential_continuous
  have hL : Continuous (pekarBarrierLaplacian p) := by
    unfold pekarBarrierLaplacian
    apply continuous_finsetSum
    intro j hj
    have hD : ContDiff ℝ ∞ (fun x => fderiv ℝ p x (momentumAxis j)) :=
      ((contDiff_infty_iff_fderiv.mp hp).2).clm_apply contDiff_const
    exact (hD.continuous_fderiv (by simp)).clm_apply continuous_const
  have hiL : Integrable (fun x => q x * pekarBarrierLaplacian p x) volume :=
    (hq.mul hL).integrable_of_hasCompactSupport hqs.mul_right
  have hf : Continuous (fun x => (φ.val.val x).re) :=
    Complex.continuous_re.comp φ.val.val.continuous
  have hfs : HasCompactSupport (fun x => (φ.val.val x).re) :=
    φ.val.property.comp_left (g := Complex.re) (by simp)
  have hiV : Integrable (fun x => (1 - V x) * (φ.val.val x).re ^ 2) volume := by
    have hi : Integrable (fun x =>
        (1 - V x) * ((φ.val.val x).re * (φ.val.val x).re)) volume :=
      ((continuous_const.sub hV).mul (hf.mul hf)).integrable_of_hasCompactSupport
        (hfs.mul_right).mul_left
    simpa only [pow_two] using hi
  have hKpoint (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
      q x * K x = (1 - V x) * (φ.val.val x).re ^ 2 -
        q x * pekarBarrierLaplacian p x := by
    have he := positiveHalfSpaceMode_real_halfSpace_equation n hn x hx
    have hqp := positiveHalfSpaceGroundSquare_mul_mode n φ x hx
    have hKeq : K x = -pekarBarrierLaplacian p x + (1 - V x) * p x := by
      dsimp only [K, p, V]
      linarith [he]
    calc
      q x * K x = q x * (-pekarBarrierLaplacian p x +
          (1 - V x) * p x) := by rw [hKeq]
      _ = (1 - V x) * (q x * p x) -
          q x * pekarBarrierLaplacian p x := by ring
      _ = _ := by rw [hqp]
  have hiK : IntegrableOn (fun x => q x * K x)
      (positiveNormalHalfSpace n) volume := by
    apply (hiV.integrableOn.sub hiL.integrableOn).congr
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet]
      with x hx
    exact (hKpoint x hx).symm
  change (∫ x in positiveNormalHalfSpace n, q x * pekarBarrierLaplacian p x) =
    (∫ x in positiveNormalHalfSpace n,
      (1 - V x) * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n, q x * K x)
  calc
    _ = ∫ x in positiveNormalHalfSpace n,
          (1 - V x) * (φ.val.val x).re ^ 2 - q x * K x := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem
              (isOpen_affinePositiveHalfSpace n 0).measurableSet] with x hx
            linarith [hKpoint x hx]
    _ = _ := integral_sub hiV.integrableOn hiK

private theorem positiveHalfSpaceGround_laplacian_integral_sum
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      positiveHalfSpaceGroundSquareFunction n φ x *
        pekarBarrierLaplacian
          (fun y => (positiveHalfSpaceModeRepresentative n y).re) x) =
      ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        positiveHalfSpaceGroundSquareFunction n φ x *
          fderiv ℝ (fun y =>
            fderiv ℝ (fun w => (positiveHalfSpaceModeRepresentative n w).re)
              y (momentumAxis j)) x (momentumAxis j) := by
  let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (positiveHalfSpaceModeRepresentative n x).re
  let q := positiveHalfSpaceGroundSquareFunction n φ
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  have hq : Continuous q :=
    (positiveHalfSpaceGroundSquareFunction_smooth n φ).continuous
  have hqs : HasCompactSupport q := positiveHalfSpaceGroundSquareFunction_compact n φ
  have hi (j : Fin 3) : IntegrableOn (fun x => q x *
      fderiv ℝ (fun y => fderiv ℝ p y (momentumAxis j)) x
        (momentumAxis j)) (positiveNormalHalfSpace n) volume := by
    have hD : ContDiff ℝ ∞ (fun y => fderiv ℝ p y (momentumAxis j)) :=
      ((contDiff_infty_iff_fderiv.mp hp).2).clm_apply contDiff_const
    exact ((hq.mul ((hD.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hqs.mul_right).integrableOn
  change (∫ x in positiveNormalHalfSpace n,
    q x * (∑ j : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ p y (momentumAxis j)) x
        (momentumAxis j))) = _
  calc
    _ = ∫ x in positiveNormalHalfSpace n, ∑ j : Fin 3,
          q x * fderiv ℝ (fun y => fderiv ℝ p y (momentumAxis j)) x
            (momentumAxis j) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        dsimp only
        rw [Finset.mul_sum])
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun j _ => hi j)]

theorem positiveHalfSpaceGround_compact_local_identity
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
      (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2) +
      (∫ x in positiveNormalHalfSpace n,
        (1 - (pekarUnitChoquardPotential x).re) * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        positiveHalfSpaceGroundSquareFunction n φ x *
          (∫ y in positiveNormalHalfSpace n,
            positiveHalfSpaceModeKernel n x y *
              (positiveHalfSpaceModeRepresentative n y).re)) =
      ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
            (momentumAxis j)) ^ 2 := by
  let A : Fin 3 → ℝ := fun j => ∫ x in positiveNormalHalfSpace n,
    (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2
  let B : Fin 3 → ℝ := fun j => ∫ x in positiveNormalHalfSpace n,
    positiveHalfSpaceGroundSquareFunction n φ x *
      fderiv ℝ (fun y =>
        fderiv ℝ (fun w => (positiveHalfSpaceModeRepresentative n w).re)
          y (momentumAxis j)) x (momentumAxis j)
  let C : Fin 3 → ℝ := fun j => ∫ x in positiveNormalHalfSpace n,
    ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
      (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
        (momentumAxis j)) ^ 2
  have hcoord (j : Fin 3) : A j + B j = C j :=
    positiveHalfSpaceGround_local_coordinate_energy n φ j
  have hsum : (∑ j : Fin 3, (A j + B j)) = ∑ j : Fin 3, C j :=
    Finset.sum_congr rfl (fun j _ => hcoord j)
  rw [Finset.sum_add_distrib] at hsum
  change (∑ j : Fin 3, A j) +
    (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
      positiveHalfSpaceGroundSquareFunction n φ x *
        fderiv ℝ (fun y =>
          fderiv ℝ (fun w => (positiveHalfSpaceModeRepresentative n w).re)
            y (momentumAxis j)) x (momentumAxis j)) = ∑ j : Fin 3, C j at hsum
  rw [← positiveHalfSpaceGround_laplacian_integral_sum n φ,
    positiveHalfSpaceGround_tested_source n hn φ] at hsum
  dsimp only [A, C] at hsum
  linarith

end Spatial.Analysis
