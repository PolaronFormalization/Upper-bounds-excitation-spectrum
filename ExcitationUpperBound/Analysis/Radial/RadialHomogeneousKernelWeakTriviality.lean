import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelRadialRepresentative
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelSmoothElimination

/-! The arbitrary real radial weak L₊ kernel is trivial. All regularity and
radiality of the classical representative are derived from the original graph. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma unitLinearized_classical_of_weak
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (P : Spatial.EuclideanSpace3 → ℝ) (hP : ContDiff ℝ ∞ P)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)) :
    ∀ x, pekarUnitLinearizedExpression P x = 0 := by
  let F : Spatial.EuclideanSpace3 → ℂ := fun x =>
    pekarUnitChoquardPotential x * (P x : ℂ) +
      (2 : ℂ) * (pekarUnitLinearizedCoulomb h x * pekarUnitChoquardRepresentative x)
  have hC : Continuous (pekarUnitLinearizedCoulomb h) :=
    (coulombPotential_continuous_vanishes
      (sobolevCrossDensity_memLp_one pekarUnitChoquard h).ofReal
      (sobolevCrossDensity_memLp_three pekarUnitChoquard h).ofReal).1
  have hPC : ContDiff ℝ ∞ (fun x => (P x : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hF : Continuous F :=
    (pekarUnitChoquardPotential_continuous.mul hPC.continuous).add
      (continuous_const.mul (hC.mul pekarUnitChoquardRepresentative_contDiff.continuous))
  have hf : pekarUnitLinearizedSource h =ᵐ[volume] F := by
    filter_upwards [pekarUnitLinearizedSource_ae h, hh] with x hx hy
    dsimp only [F]
    rw [hx, hy]
  have he := classicalLaplacian_eq_of_weak 1 _ _ (fun x => (P x : ℂ)) F hPC hF hh hf hw
  have hpot (x : Spatial.EuclideanSpace3) : pekarUnitLinearizedCoulomb h x =
      coulombPotential (fun y => pekarUnitChoquardRepresentative y * (P y : ℂ)) x := by
    rw [pekarUnitLinearizedCoulomb_eq_real h hr]
    unfold coulombPotential
    apply integral_congr_ae
    filter_upwards [hh] with y hy
    rw [hy]
  intro x
  have hx := he x
  dsimp only [F] at hx
  rw [hpot x] at hx
  simp only [Complex.ofReal_one, one_mul] at hx
  unfold pekarUnitLinearizedExpression
  linear_combination hx

theorem pekarUnitLinearized_weak_radial_kernel_trivial
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hrad : ∀ U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3,
      orthogonalPullback U (h.val (SobolevMultiIndex.zero 1)) = h.val (SobolevMultiIndex.zero 1))
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)) :
    h = 0 := by
  obtain ⟨P, hP, hPrad, hh⟩ := exists_unitLinearized_smooth_radial h hr hw hrad
  exact (pekarUnitLinearized_smooth_radial_kernel_trivial P hP hPrad h hh
    (unitLinearized_classical_of_weak h hr P hP hh hw)).2

end Spatial.Analysis
