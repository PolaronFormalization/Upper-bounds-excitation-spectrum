import ExcitationUpperBound.Analysis.Coherent.ClassicalWeakElliptic
import ExcitationUpperBound.Pekar.Radial.RadialChain

/-! Real embedding commutes with the actual three-coordinate classical
Laplacian. This is the scalar-to-complex bridge for normalized radial PDEs. -/
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

lemma spatialClassicalLaplacian_continuous {P : Spatial.EuclideanSpace3 → ℂ}
    (hP : ContDiff ℝ ∞ P) : Continuous (spatialClassicalLaplacian P) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
  unfold spatialClassicalLaplacian
  apply continuous_finsetSum Finset.univ
  intro j hj
  have hjc : ContDiff ℝ ∞ (fun x => fderiv ℝ P x (momentumAxis j)) :=
    hd.clm_apply contDiff_const
  exact (hjc.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma ofReal_direction (P : Spatial.EuclideanSpace3 → ℝ)
    (hP : ContDiff ℝ ∞ P) (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => (P y : ℂ)) x v = ((fderiv ℝ P x v : ℝ) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hP.differentiable (by simp)) x).hasFDerivAt)
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 => (P y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ P x)) x at hd
  rw [hd.fderiv]
  rfl

lemma spatialClassicalLaplacian_ofReal (P : Spatial.EuclideanSpace3 → ℝ)
    (hP : ContDiff ℝ ∞ P) (x : Spatial.EuclideanSpace3) :
    spatialClassicalLaplacian (fun y => (P y : ℂ)) x =
      ((pekarBarrierLaplacian P x : ℝ) : ℂ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
  have hsecond (j : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ (fun z => (P z : ℂ)) y (momentumAxis j)) x (momentumAxis j) =
      ((fderiv ℝ (fun y => fderiv ℝ P y (momentumAxis j)) x (momentumAxis j) : ℝ) : ℂ) := by
    have he : (fun y => fderiv ℝ (fun z => (P z : ℂ)) y (momentumAxis j)) =
        fun y => ((fderiv ℝ P y (momentumAxis j) : ℝ) : ℂ) := by
      funext y
      exact ofReal_direction P hP y (momentumAxis j)
    rw [he]
    exact ofReal_direction _ (hd.clm_apply contDiff_const) x (momentumAxis j)
  unfold spatialClassicalLaplacian pekarBarrierLaplacian
  simp_rw [hsecond]
  simp only [Fin.sum_univ_three, Complex.ofReal_add]

end Spatial.Analysis
