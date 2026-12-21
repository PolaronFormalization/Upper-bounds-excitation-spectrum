import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeAxis

/-! Real linearity of the literal Coulomb source, including the integrability
needed to split its pointwise integral. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private lemma crossDensity_add_ae (u h k : SobolevWeakSpace 1) :
    sobolevCrossDensity u (h + k) =ᵐ[volume]
      (fun x => sobolevCrossDensity u h x + sobolevCrossDensity u k x) := by
  filter_upwards [Lp.coeFn_add (h.val (SobolevMultiIndex.zero 1))
    (k.val (SobolevMultiIndex.zero 1))] with x hx
  change (h + k).val (SobolevMultiIndex.zero 1) x =
    h.val (SobolevMultiIndex.zero 1) x + k.val (SobolevMultiIndex.zero 1) x at hx
  simp only [sobolevCrossDensity, hx, mul_add, Complex.add_re]

lemma pekarUnitLinearizedCoulomb_add (h k : SobolevWeakSpace 1)
    (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb (h + k) x =
      pekarUnitLinearizedCoulomb h x + pekarUnitLinearizedCoulomb k x := by
  unfold pekarUnitLinearizedCoulomb coulombPotential
  have hae : (fun y => (‖x - y‖⁻¹ : ℂ) *
      (sobolevCrossDensity pekarUnitChoquard (h + k) y : ℂ)) =ᵐ[volume]
      (fun y => (‖x - y‖⁻¹ : ℂ) *
        (sobolevCrossDensity pekarUnitChoquard h y : ℂ) +
        (‖x - y‖⁻¹ : ℂ) *
        (sobolevCrossDensity pekarUnitChoquard k y : ℂ)) := by
    filter_upwards [crossDensity_add_ae pekarUnitChoquard h k] with y hy
    rw [hy]
    push_cast
    ring
  rw [integral_congr_ae hae]
  exact integral_add
    (integrable_coulombPotential
      (sobolevCrossDensity_memLp_one pekarUnitChoquard h).ofReal
      (sobolevCrossDensity_memLp_three pekarUnitChoquard h).ofReal x)
    (integrable_coulombPotential
      (sobolevCrossDensity_memLp_one pekarUnitChoquard k).ofReal
      (sobolevCrossDensity_memLp_three pekarUnitChoquard k).ofReal x)

lemma pekarUnitLinearizedCoulomb_real_smul (t : ℝ) (h : SobolevWeakSpace 1)
    (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb (t • h) x =
      (t : ℂ) * pekarUnitLinearizedCoulomb h x := by
  unfold pekarUnitLinearizedCoulomb coulombPotential
  have hae : (fun y => (‖x - y‖⁻¹ : ℂ) *
      (sobolevCrossDensity pekarUnitChoquard (t • h) y : ℂ)) =ᵐ[volume]
      (fun y => (t : ℂ) * ((‖x - y‖⁻¹ : ℂ) *
        (sobolevCrossDensity pekarUnitChoquard h y : ℂ))) := by
    filter_upwards [sobolevCrossDensity_real_smul_right_ae t pekarUnitChoquard h]
      with y hy
    rw [hy]
    push_cast
    ring
  rw [integral_congr_ae hae]
  exact integral_const_mul _ _

lemma positiveHalfSpaceModeSobolev_eq_axis_sum (n : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeSobolev n =
      ∑ j : Fin 3, (n j : ℝ) • positiveHalfSpaceModeSobolev (momentumAxis j) := by
  apply sobolevWeakSpace_zeroth_injective 1
  change (positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1) =
    (∑ j : Fin 3, (n j : ℝ) •
      positiveHalfSpaceModeSobolev (momentumAxis j)).val (SobolevMultiIndex.zero 1)
  apply Lp.ext
  have hsum : (∑ j : Fin 3, (n j : ℝ) •
      positiveHalfSpaceModeSobolev (momentumAxis j)).val (SobolevMultiIndex.zero 1) =
      ∑ j : Fin 3, (n j : ℝ) •
        (positiveHalfSpaceModeSobolev (momentumAxis j)).val
          (SobolevMultiIndex.zero 1) := by
    change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
      (∑ j : Fin 3, (n j : ℝ) •
        positiveHalfSpaceModeSobolev (momentumAxis j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
      ((n j : ℝ) • positiveHalfSpaceModeSobolev (momentumAxis j)) = _
    rw [ContinuousLinearMap.map_smul_of_tower]
    rfl
  rw [hsum]
  filter_upwards [positiveHalfSpaceModeSobolev_zeroth_ae n,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 =>
      (n j : ℝ) • (positiveHalfSpaceModeSobolev (momentumAxis j)).val
        (SobolevMultiIndex.zero 1)),
    ae_all_iff.mpr (fun j : Fin 3 => Lp.coeFn_smul (n j : ℝ)
      ((positiveHalfSpaceModeSobolev (momentumAxis j)).val
        (SobolevMultiIndex.zero 1))),
    ae_all_iff.mpr (fun j : Fin 3 =>
      positiveHalfSpaceModeSobolev_zeroth_ae (momentumAxis j))]
      with x hx hs hc hd
  rw [hx, hs]
  simp only [Finset.sum_apply, Pi.smul_apply] at hc ⊢
  simp_rw [hc, hd]
  have hn : (∑ j : Fin 3, n j • momentumAxis j) = n := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      momentumAxis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr n
  calc
    -fderiv ℝ pekarUnitChoquardRepresentative x n =
      -fderiv ℝ pekarUnitChoquardRepresentative x
        (∑ j : Fin 3, n j • momentumAxis j) :=
          congrArg (fun v : Spatial.EuclideanSpace3 =>
            -fderiv ℝ pekarUnitChoquardRepresentative x v) hn.symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, Complex.real_smul, smul_eq_mul]
      push_cast
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

end Spatial.Analysis
