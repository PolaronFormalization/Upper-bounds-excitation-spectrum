import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationResponse

/-! The scalar dilation response transfers to the literal spatial L₊
expression. The spatial origin follows from continuity, not a false norm
chain rule at zero. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

def pekarUnitDilationRealRepresentative (x : Spatial.EuclideanSpace3) : ℝ :=
  (pekarUnitDilationRepresentative x).re

lemma pekarUnitDilationRealRepresentative_contDiff : ContDiff ℝ ∞ pekarUnitDilationRealRepresentative :=
  Complex.reCLM.contDiff.comp pekarUnitDilationRepresentative_contDiff

lemma pekarUnitDilationRealRepresentative_radial (x : Spatial.EuclideanSpace3) :
    pekarUnitDilationRealRepresentative x = pekarUnitDilationRadialProfile ‖x‖ := by
  have h := congrArg Complex.re (pekarUnitDilationRepresentative_radial x)
  change (pekarUnitDilationRepresentative x).re = pekarUnitDilationRadialProfile ‖x‖
  simpa only [Complex.ofReal_re] using h

lemma pekarUnitDilationRealRepresentative_cast (x : Spatial.EuclideanSpace3) :
    (pekarUnitDilationRealRepresentative x : ℂ) = pekarUnitDilationRepresentative x := by
  rw [pekarUnitDilationRealRepresentative_radial, pekarUnitDilationRepresentative_radial]

lemma pekarUnitDilationSobolev_real_ae :
    pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (pekarUnitDilationRealRepresentative x : ℂ)) :=
  pekarUnitDilationSobolev_zeroth_ae.trans
    (Eventually.of_forall (fun x => (pekarUnitDilationRealRepresentative_cast x).symm))

private lemma unit_potential_density : pekarUnitChoquardPotential =
    coulombPotential (fun y => ((pekarUnitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ)) := by
  unfold pekarUnitChoquardPotential
  apply congrArg coulombPotential
  funext y
  rw [pekarUnitChoquardRepresentative_radial_profile, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.ofReal_pow] using
    congrArg (fun z : ℝ => (z : ℂ)) (sq_abs (pekarUnitChoquardRadialProfile ‖y‖))

private lemma real_radial_coulomb_value (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 3 volume)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      (((coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (‖x‖ • momentumAxis 2)).re : ℝ) : ℂ) := by
  have he : coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (‖x‖ • momentumAxis 2) := by
    by_cases hx : x = 0
    · subst x
      simp
    · rw [coulombPotential_radial_newton ρ h₁ h₃ x hx,
        coulombPotential_radial_axis ρ h₁ h₃ (norm_pos_iff.mpr hx)]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact congrArg Complex.re he
  · simp only [coulombPotential_ofReal_im, Complex.ofReal_im]

lemma pekarUnitChoquardPotential_radial_real (x : Spatial.EuclideanSpace3) :
    pekarUnitChoquardPotential x = (pekarUnitChoquardRadialPotential ‖x‖ : ℂ) := by
  have he := real_radial_coulomb_value (fun r : ℝ => pekarUnitChoquardRadialProfile r ^ 2)
    pekarUnitChoquardRadial_square_memLp_one pekarUnitChoquardRadial_square_memLp_three x
  rw [← unit_potential_density] at he
  exact he

private lemma dilation_density_eq :
    (fun y => pekarUnitChoquardRepresentative y * (pekarUnitDilationRealRepresentative y : ℂ)) =
      (fun y : Spatial.EuclideanSpace3 => ((pekarUnitChoquardRadialProfile ‖y‖ *
        pekarUnitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) := by
  funext y
  rw [pekarUnitChoquardRepresentative_radial_profile, pekarUnitDilationRealRepresentative_radial,
    ← Complex.ofReal_mul]

private lemma dilation_laplacian_radial (y : Spatial.EuclideanSpace3) (hy : y ≠ 0) :
    spatialClassicalLaplacian (fun z => (pekarUnitDilationRealRepresentative z : ℂ)) y =
      ((deriv (deriv pekarUnitDilationRadialProfile) ‖y‖ +
        2 / ‖y‖ * deriv pekarUnitDilationRadialProfile ‖y‖ : ℝ) : ℂ) := by
  have hfn : pekarUnitDilationRealRepresentative = fun z => pekarUnitDilationRadialProfile ‖z‖ :=
    funext pekarUnitDilationRealRepresentative_radial
  rw [spatialClassicalLaplacian_ofReal _ pekarUnitDilationRealRepresentative_contDiff, hfn,
    pekarRadialComposition_laplacian _ pekarUnitDilationRadialProfile_contDiff y hy]

private lemma dilation_linearized_continuous :
    Continuous (pekarUnitLinearizedExpression pekarUnitDilationRealRepresentative) := by
  have hPC : ContDiff ℝ ∞ (fun y => (pekarUnitDilationRealRepresentative y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp pekarUnitDilationRealRepresentative_contDiff
  have hC : Continuous (coulombPotential (fun y =>
      pekarUnitChoquardRepresentative y * (pekarUnitDilationRealRepresentative y : ℂ))) := by
    rw [dilation_density_eq]
    exact (coulombPotential_continuous_vanishes pekarUnitDilation_density_memLp_one.ofReal
      pekarUnitDilation_density_memLp_three.ofReal).1
  exact (((spatialClassicalLaplacian_continuous hPC).neg.add hPC.continuous).sub
    (pekarUnitChoquardPotential_continuous.mul hPC.continuous)).sub
    ((continuous_const.mul pekarUnitChoquardRepresentative_contDiff.continuous).mul hC)

private lemma dilation_linearized_off_origin (y : Spatial.EuclideanSpace3) (hy : y ≠ 0) :
    pekarUnitLinearizedExpression pekarUnitDilationRealRepresentative y =
      (-2 : ℂ) * pekarUnitChoquardRepresentative y := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hCr := real_radial_coulomb_value
    (fun r : ℝ => pekarUnitChoquardRadialProfile r * pekarUnitDilationRadialProfile r)
    pekarUnitDilation_density_memLp_one pekarUnitDilation_density_memLp_three y
  have he := congrArg (fun z : ℝ => (z : ℂ)) (pekarUnitDilation_linearized_radial hr)
  push_cast at he
  unfold pekarUnitLinearizedExpression
  rw [dilation_laplacian_radial y hy, dilation_density_eq, hCr,
    pekarUnitDilationRealRepresentative_radial, pekarUnitChoquardPotential_radial_real,
    pekarUnitChoquardRepresentative_radial_profile]
  push_cast
  linear_combination he

/-- The actual smooth H¹ response satisfies L₊R=−2Q everywhere. -/
theorem pekarUnitDilation_linearized_spatial (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedExpression pekarUnitDilationRealRepresentative x =
      (-2 : ℂ) * pekarUnitChoquardRepresentative x := by
  have hright : Continuous (fun y => (-2 : ℂ) * pekarUnitChoquardRepresentative y) :=
    continuous_const.mul pekarUnitChoquardRepresentative_contDiff.continuous
  have hae : pekarUnitLinearizedExpression pekarUnitDilationRealRepresentative =ᵐ[volume]
      (fun y => (-2 : ℂ) * pekarUnitChoquardRepresentative y) := by
    filter_upwards [show ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ 0 from ae_iff.mpr (by simp)] with y hy
    exact dilation_linearized_off_origin y hy
  exact congrFun (continuous_eq_of_ae_eq_volume dilation_linearized_continuous hright hae) x

end Spatial.Analysis
