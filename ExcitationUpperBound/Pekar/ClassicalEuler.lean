import ExcitationUpperBound.Pekar.NewtonPotentialDerivative
import ExcitationUpperBound.Analysis.WeakEllipticFourierCharacterization
import ExcitationUpperBound.Analysis.Sobolev.SobolevEllipticFourier

/-! The all-point classical Euler equation is derived from the original weak
equation, not imposed on the smooth representative. H⁴ supplies classical
second derivatives; the existing H² Fourier symbol identifies their sum. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private def indexTwoToFour (β : SobolevMultiIndex 2) : SobolevMultiIndex 4 :=
  ⟨β.val, β.property.trans (by norm_num)⟩

private def orderFourToTwo (g : SobolevWeakSpace 4) : SobolevWeakSpace 2 := by
  let v : SobolevAmbient 2 := WithLp.toLp 2 (fun β => g.val (indexTwoToFour β))
  refine ⟨v, (mem_sobolevWeakGraph_iff v).mpr ?_⟩
  intro β φ
  exact ((mem_sobolevWeakGraph_iff g.val).mp g.property) (indexTwoToFour β) φ

private lemma orderFourToTwo_zero (g : SobolevWeakSpace 4) :
    (orderFourToTwo g).val (SobolevMultiIndex.zero 2) = g.val (SobolevMultiIndex.zero 4) := rfl

private lemma classical_rep_eq_minimizer (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (g : SobolevWeakSpace 4)
    (hg : g.val (SobolevMultiIndex.zero 4) = u.val (SobolevMultiIndex.zero 1)) :
    sobolevClassicalRepresentative g = pekarMinimizerRepresentative u := by
  have hrep := sobolevClassicalRepresentative_ae (r := 2) g
  rw [hg] at hrep
  exact continuous_eq_of_ae_eq_volume
    (sobolevClassicalRepresentative_contDiff (r := 2) g).continuous
    (continuous_pekarMinimizerRepresentative u)
    (hrep.trans (pekarMinimizerRepresentative_ae u hmass henergy))

private lemma second_derivative_ae (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (g : SobolevWeakSpace 4)
    (hg : g.val (SobolevMultiIndex.zero 4) = u.val (SobolevMultiIndex.zero 1)) (j : Fin 3) :
    (orderFourToTwo g).val (SobolevMultiIndex.pureAxis 2 j) =ᵐ[volume]
      fun x => fderiv ℝ (fun y => fderiv ℝ (pekarMinimizerRepresentative u) y (momentumAxis j))
        x (momentumAxis j) := by
  let β := indexTwoToFour (SobolevMultiIndex.pureAxis 2 j)
  have hβ : β.degree ≤ 2 := by
    change (∑ k : Fin 3, (SobolevMultiIndex.pureAxis 2 j).val k) ≤ 2
    exact (SobolevMultiIndex.pureAxis 2 j).property
  have hd := (sobolevClassicalRepresentative_derivative (r := 2) g β hβ).2.2
  rw [classical_rep_eq_minimizer u hmass henergy g hg] at hd
  have hword : β.word = [j, j] := by fin_cases j <;> rfl
  rw [hword] at hd
  exact hd.symm

/-- The classical coordinate Laplacian of the fixed ordinary representative. -/
def pekarClassicalLaplacian (u : SobolevWeakSpace 1)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  ∑ j : Fin 3, fderiv ℝ
    (fun y => fderiv ℝ (pekarMinimizerRepresentative u) y (momentumAxis j))
    x (momentumAxis j)

/-- The actual continuous ordinary Yukawa representative satisfies the
classical equation with μ=−3e(1) and the original potential U=(1/(2π))Cρ. -/
theorem pekar_real_minimizer_classical_euler (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (x : Spatial.EuclideanSpace3) :
    -pekarClassicalLaplacian u x +
      ((-3 * pekarMassEnergy 1 : ℝ) : ℂ) * pekarMinimizerRepresentative u x =
      pekarCoulombPotential u x * pekarMinimizerRepresentative u x := by
  obtain ⟨g, hg⟩ := exists_pekar_minimizer_all_sobolev u hmass henergy hu 4
  let v := orderFourToTwo g
  let μ : ℝ := -3 * pekarMassEnergy 1
  have hz : v.val (SobolevMultiIndex.zero 2) = u.val (SobolevMultiIndex.zero 1) :=
    (orderFourToTwo_zero g).trans hg
  have hsource := (weakLaplacianEquation_iff_fourier_ae μ
    (u.val (SobolevMultiIndex.zero 1)) (pekarPotentialElectron u)).mp
      (pekar_minimizer_weakLaplacianEquation u hmass henergy)
  have hsymbol := sobolevEllipticTestOperator_fourier_ae μ v
  rw [hz] at hsymbol
  have hclass : sobolevEllipticTestOperator μ v = pekarPotentialElectron u := by
    apply physicalFourierUnitary.injective
    apply Lp.ext
    exact hsymbol.trans hsource
  let a := fun j : Fin 3 => v.val (SobolevMultiIndex.pureAxis 2 j)
  let z := v.val (SobolevMultiIndex.zero 2)
  have hcoords : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, ∀ j : Fin 3,
      a j y = fderiv ℝ (fun t => fderiv ℝ (pekarMinimizerRepresentative u) t (momentumAxis j))
        y (momentumAxis j) :=
    ae_all_iff.mpr (fun j => second_derivative_ae u hmass henergy g hg j)
  have hzrep : z =ᵐ[volume] pekarMinimizerRepresentative u := by
    change v.val (SobolevMultiIndex.zero 2) =ᵐ[volume] _
    rw [hz]
    exact pekarMinimizerRepresentative_ae u hmass henergy
  have hae : (fun y : Spatial.EuclideanSpace3 =>
      -(∑ j : Fin 3, fderiv ℝ
        (fun t => fderiv ℝ (pekarMinimizerRepresentative u) t (momentumAxis j)) y (momentumAxis j)) +
        (μ : ℂ) * pekarMinimizerRepresentative u y) =ᵐ[volume]
      fun y => pekarCoulombPotential u y * pekarMinimizerRepresentative u y := by
    filter_upwards [Lp.coeFn_add (-(∑ j, a j)) ((μ : ℂ) • z),
      Lp.coeFn_neg (∑ j, a j), Lp.coeFn_fun_finsetSum Finset.univ a,
      Lp.coeFn_smul (μ : ℂ) z, hcoords, hzrep,
      pekarPotentialMul_ae u (u.val (SobolevMultiIndex.zero 1)),
      pekarMinimizerRepresentative_ae u hmass henergy]
        with y hadd hneg hsum hsmul hc hzr hp hur
    change pekarPotentialElectron u y = pekarCoulombPotential u y *
      u.val (SobolevMultiIndex.zero 1) y at hp
    have he := congrArg (fun f : Spatial.OnePhonon => f y) hclass
    rw [sobolevEllipticTestOperator_apply] at he
    change (-(∑ j, a j) + (μ : ℂ) • z) y = pekarPotentialElectron u y at he
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hsum, hsmul, Pi.smul_apply,
      smul_eq_mul, hzr, hp, hur] at he
    simpa only [hc] using he
  have hs := (pekar_real_minimizer_smooth u hmass henergy hu).1
  have hc₁ (j : Fin 3) : ContDiff ℝ ∞
      (fun y : Spatial.EuclideanSpace3 => fderiv ℝ (pekarMinimizerRepresentative u) y (momentumAxis j)) := by
    have hd : ContDiff ℝ ∞
        (fderiv ℝ (pekarMinimizerRepresentative u)) :=
      (contDiff_infty_iff_fderiv.mp hs).2
    exact hd.clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => momentumAxis j))
  have hc₂ (j : Fin 3) : Continuous (fun y : Spatial.EuclideanSpace3 => fderiv ℝ
      (fun t => fderiv ℝ (pekarMinimizerRepresentative u) t (momentumAxis j)) y (momentumAxis j)) :=
    ((hc₁ j).continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => momentumAxis j))
  have hleft : Continuous (fun y : Spatial.EuclideanSpace3 =>
      -(∑ j : Fin 3, fderiv ℝ
        (fun t => fderiv ℝ (pekarMinimizerRepresentative u) t (momentumAxis j)) y (momentumAxis j)) +
        (μ : ℂ) * pekarMinimizerRepresentative u y) :=
    (continuous_finsetSum Finset.univ (fun j _ => hc₂ j)).neg.add
      (continuous_const.mul hs.continuous)
  have he := continuous_eq_of_ae_eq_volume hleft
    ((pekarCoulombPotential_continuous u).mul hs.continuous) hae
  exact congrFun he x

end Spatial.Analysis
