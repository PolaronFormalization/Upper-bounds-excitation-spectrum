import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelTriviality
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationWeak

/-! A classical homogeneous zero expression is packaged into the original
weak predicate, with the source's L² membership actually proved. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff ENNReal
namespace Spatial.Analysis

theorem radialHomogeneous_zero_of_classical
    (P : Spatial.EuclideanSpace3 → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (hzero : ∀ x, pekarUnitHomogeneousExpression P x = 0) :
    (∀ x, P x = 0) ∧ h = 0 := by
  let v := radialHomogeneousProfile P
  have hh' : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (v ‖x‖ : ℂ)) := by
    filter_upwards [hh] with x hx
    rw [hx, radialHomogeneousProfile_radial P hrad x]
  have hW : MemLp (fun x : Spatial.EuclideanSpace3 =>
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)) 2 volume :=
    pekarUnitChoquard_volterraTerm_memLp_two v (radialHomogeneousProfile_contDiff P hP).continuous h hh'
  obtain ⟨B, hB, hb⟩ := exists_pekarUnitChoquardPotential_bound
  have hV : MemLp pekarUnitChoquardPotential ∞ volume :=
    memLp_top_of_bound pekarUnitChoquardPotential_continuous.aestronglyMeasurable B
      (Eventually.of_forall hb)
  let F : Spatial.EuclideanSpace3 → ℂ := fun x => pekarUnitChoquardPotential x *
    h.val (SobolevMultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)
  have hF : MemLp F 2 volume := by
    have hp : MemLp (fun x => pekarUnitChoquardPotential x *
        h.val (SobolevMultiIndex.zero 1) x) 2 volume := hV.mul (Lp.memLp _)
    exact hp.sub hW
  let f : Spatial.OnePhonon := hF.toLp F
  have hf : f =ᵐ[volume] F := hF.coeFn_toLp
  have hfc : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x * (P x : ℂ) -
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)) := by
    filter_upwards [hf, hh] with x hx hy
    rw [hx]
    dsimp only [F]
    rw [hy]
  have hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) f := by
    apply weakLaplacianEquation_of_classical 1 _ f (fun x => (P x : ℂ)) _
      (Complex.ofRealCLM.contDiff.comp hP) hh hfc
    intro x
    have he := hzero x
    unfold pekarUnitHomogeneousExpression at he
    simp only [Complex.ofReal_one, one_mul]
    linear_combination he
  exact radialHomogeneousKernel_trivial P hP hrad h hh f hf hw

end Spatial.Analysis
