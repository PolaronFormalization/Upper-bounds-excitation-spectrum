import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationWeak

/-! Only the literal linearity identities required for radial rank-one
elimination. They concern actual ordinary functions and existing integrals,
not an assumed linearized operator or domain. -/
noncomputable section
open MeasureTheory
open scoped ContDiff Interval
namespace Spatial.Analysis

private lemma direction_const (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (c : ℂ) (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => c * F y) x v = c * fderiv ℝ F x v := by
  have hd := (((hF.differentiable (by simp)) x).hasFDerivAt).const_smul c
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T v) hd.fderiv
  exact he

private lemma direction_sub (F G : Spatial.EuclideanSpace3 → ℂ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (c : ℂ)
    (x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => F y - c * G y) x v =
      fderiv ℝ F x v - c * fderiv ℝ G x v := by
  have hd := (((hF.differentiable (by simp)) x).hasFDerivAt).sub
    ((((hG.differentiable (by simp)) x).hasFDerivAt).const_smul c)
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T v) hd.fderiv
  exact he

private lemma lap_const (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (c : ℂ) (x : Spatial.EuclideanSpace3) :
    spatialClassicalLaplacian (fun y => c * F y) x = c * spatialClassicalLaplacian F x := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ F) := (contDiff_infty_iff_fderiv.mp hF).2
  have he (j : Fin 3) : (fun y => fderiv ℝ (fun z => c * F z) y (momentumAxis j)) =
      (fun y => c * fderiv ℝ F y (momentumAxis j)) :=
    funext (fun y => direction_const F hF c y (momentumAxis j))
  unfold spatialClassicalLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he, direction_const _ (hdf.clm_apply contDiff_const)]

private lemma lap_sub (F G : Spatial.EuclideanSpace3 → ℂ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (c : ℂ)
    (x : Spatial.EuclideanSpace3) :
    spatialClassicalLaplacian (fun y => F y - c * G y) x =
      spatialClassicalLaplacian F x - c * spatialClassicalLaplacian G x := by
  have hdF := (contDiff_infty_iff_fderiv.mp hF).2
  have hdG := (contDiff_infty_iff_fderiv.mp hG).2
  have he (j : Fin 3) : (fun y => fderiv ℝ (fun z => F z - c * G z) y (momentumAxis j)) =
      (fun y => fderiv ℝ F y (momentumAxis j) - c * fderiv ℝ G y (momentumAxis j)) :=
    funext (fun y => direction_sub F G hF hG c y (momentumAxis j))
  unfold spatialClassicalLaplacian
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he, direction_sub _ _ (hdF.clm_apply contDiff_const) (hdG.clm_apply contDiff_const)]

lemma radialHomogeneousVolterraTerm_sub_const (q v w : ℝ → ℝ)
    (hq : Continuous q) (hv : Continuous v) (hw : Continuous w) (c r : ℝ) :
    radialHomogeneousVolterraTerm q (fun s => v s - c * w s) r =
      radialHomogeneousVolterraTerm q v r - c * radialHomogeneousVolterraTerm q w r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have h₁ : IntervalIntegrable (fun s => radialVolterraKernel r s * q s * v s) volume 0 r :=
    ((hk.mul hq).mul hv).intervalIntegrable 0 r
  have h₂ : IntervalIntegrable (fun s => c * (radialVolterraKernel r s * q s * w s)) volume 0 r :=
    (((hk.mul hq).mul hw).const_mul c).intervalIntegrable 0 r
  have he : (fun s => radialVolterraKernel r s * q s * (v s - c * w s)) =
      (fun s => radialVolterraKernel r s * q s * v s - c * (radialVolterraKernel r s * q s * w s)) := by
    funext s
    ring
  unfold radialHomogeneousVolterraTerm
  rw [he, intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul]
  ring

lemma pekarUnitHomogeneousExpression_sub_const (P S : Spatial.EuclideanSpace3 → ℝ)
    (hP : ContDiff ℝ ∞ P) (hS : ContDiff ℝ ∞ S) (c : ℝ) (x : Spatial.EuclideanSpace3) :
    pekarUnitHomogeneousExpression (fun y => P y - c * S y) x =
      pekarUnitHomogeneousExpression P x - (c : ℂ) * pekarUnitHomogeneousExpression S x := by
  have hcast : (fun y => ((P y - c * S y : ℝ) : ℂ)) =
      (fun y => (P y : ℂ) - (c : ℂ) * (S y : ℂ)) := by
    funext y
    push_cast
    <;> rfl
  have hp : radialHomogeneousProfile (fun y => P y - c * S y) =
      fun r => radialHomogeneousProfile P r - c * radialHomogeneousProfile S r := rfl
  have hPC : ContDiff ℝ ∞ (fun y => (P y : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hSC : ContDiff ℝ ∞ (fun y => (S y : ℂ)) := Complex.ofRealCLM.contDiff.comp hS
  have hLap := lap_sub (fun y => (P y : ℂ)) (fun y => (S y : ℂ)) hPC hSC (c : ℂ) x
  unfold pekarUnitHomogeneousExpression
  rw [hcast, hLap, hp,
    radialHomogeneousVolterraTerm_sub_const _ _ _ pekarUnitChoquardRadialProfile_continuous
      (radialHomogeneousProfile_contDiff P hP).continuous (radialHomogeneousProfile_contDiff S hS).continuous]
  push_cast
  ring

lemma pekarUnitLinearizedExpression_const_mul (P : Spatial.EuclideanSpace3 → ℝ)
    (hP : ContDiff ℝ ∞ P) (c : ℝ) (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedExpression (fun y => c * P y) x =
      (c : ℂ) * pekarUnitLinearizedExpression P x := by
  have hcast : (fun y => ((c * P y : ℝ) : ℂ)) =
      (fun y => (c : ℂ) * (P y : ℂ)) := by
    funext y
    exact Complex.ofReal_mul _ _
  have hC : coulombPotential (fun y => pekarUnitChoquardRepresentative y * ((c * P y : ℝ) : ℂ)) x =
      (c : ℂ) * coulombPotential (fun y => pekarUnitChoquardRepresentative y * (P y : ℂ)) x := by
    unfold coulombPotential
    have he : (fun y : Spatial.EuclideanSpace3 => (‖x - y‖⁻¹ : ℂ) *
        (pekarUnitChoquardRepresentative y * ((c * P y : ℝ) : ℂ))) =
        (fun y => (c : ℂ) * ((‖x - y‖⁻¹ : ℂ) * (pekarUnitChoquardRepresentative y * (P y : ℂ)))) := by
      funext y
      rw [Complex.ofReal_mul]
      ring
    rw [he, integral_const_mul]
  have hPC : ContDiff ℝ ∞ (fun y => (P y : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hLap := lap_const (fun y => (P y : ℂ)) hPC (c : ℂ) x
  unfold pekarUnitLinearizedExpression
  rw [hcast, hLap, hC]
  push_cast
  ring

end Spatial.Analysis
