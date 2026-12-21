import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationRepresentative
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationFinite

/-! The Coulomb potential of the actual dilation density QR is computed by
signed Newton and the proved finite/improper integration-by-parts moments. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval ContDiff
namespace Spatial.Analysis

def pekarUnitChoquardRadialPotential (r : ℝ) : ℝ :=
  (pekarUnitChoquardPotential (r • momentumAxis 2)).re

private lemma unit_potential_density : pekarUnitChoquardPotential =
    coulombPotential (fun y => ((pekarUnitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ)) := by
  unfold pekarUnitChoquardPotential
  apply congrArg coulombPotential
  funext y
  rw [pekarUnitChoquardRepresentative_radial_profile, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.ofReal_pow] using
    congrArg (fun z : ℝ => (z : ℂ)) (sq_abs (pekarUnitChoquardRadialProfile ‖y‖))

lemma pekarUnitChoquardRadialPotential_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt pekarUnitChoquardRadialPotential
      (-(4 * Real.pi) * (∫ s in (0 : ℝ)..r, s ^ 2 * pekarUnitChoquardRadialProfile s ^ 2) / r ^ 2) r := by
  have he : pekarUnitChoquardRadialPotential = fun t =>
      (coulombPotential (fun y => ((pekarUnitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ))
        (t • momentumAxis 2)).re := by
    funext t
    rw [pekarUnitChoquardRadialPotential, unit_potential_density]
  rw [he]
  exact coulombPotential_radial_hasDerivAt (pekarUnitChoquardRadialProfile_continuous.pow 2)
    (fun s hs => sq_nonneg _) pekarUnitChoquardRadial_square_memLp_one
      pekarUnitChoquardRadial_square_memLp_three hr

private lemma dilation_cross_ae : sobolevCrossDensity pekarUnitChoquard pekarUnitDilationSobolev =ᵐ[volume]
    (fun x => pekarUnitChoquardRadialProfile ‖x‖ * pekarUnitDilationRadialProfile ‖x‖) := by
  filter_upwards [pekarUnitChoquard_zeroth_ae, pekarUnitDilationSobolev_radial_ae] with x hx hy
  change (star (pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x) *
    pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) x).re = _
  rw [hx, hy, pekarUnitChoquardRepresentative_radial_profile]
  have hs : star (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) =
      (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma pekarUnitDilation_density_memLp_one :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardRadialProfile ‖x‖ *
      pekarUnitDilationRadialProfile ‖x‖) 1 volume :=
  (memLp_congr_ae dilation_cross_ae).mp
    (sobolevCrossDensity_memLp_one pekarUnitChoquard pekarUnitDilationSobolev)

lemma pekarUnitDilation_density_memLp_three :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardRadialProfile ‖x‖ *
      pekarUnitDilationRadialProfile ‖x‖) 3 volume :=
  (memLp_congr_ae dilation_cross_ae).mp
    (sobolevCrossDensity_memLp_three pekarUnitChoquard pekarUnitDilationSobolev)

private lemma finite_kernel_integral (ρ : ℝ → ℝ) (hρ : Continuous ρ) (r : ℝ) :
    (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s) =
      (∫ s in (0 : ℝ)..r, s * ρ s) - (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r := by
  have h₁ : IntervalIntegrable (fun s : ℝ => s * ρ s) volume 0 r :=
    (continuous_id.mul hρ).intervalIntegrable 0 r
  have h₂ : IntervalIntegrable (fun s : ℝ => s ^ 2 * ρ s / r) volume 0 r :=
    (((continuous_id.pow 2).mul hρ).div_const r).intervalIntegrable 0 r
  calc
    _ = ∫ s in (0 : ℝ)..r, (s * ρ s - s ^ 2 * ρ s / r) := by
      apply intervalIntegral.integral_congr
      intro s hs
      unfold radialVolterraKernel
      ring
    _ = _ := by rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_div]

/-- Exact radial C(QR)=V+(r/2)V', with all signed Coulomb integrals justified
by the actual R∈H¹ construction. -/
theorem pekarUnitDilation_coulomb_radial {r : ℝ} (hr : 0 < r) :
    (coulombPotential (fun y => ((pekarUnitChoquardRadialProfile ‖y‖ *
      pekarUnitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) (r • momentumAxis 2)).re =
      pekarUnitChoquardRadialPotential r + r / 2 * deriv pekarUnitChoquardRadialPotential r := by
  let q := pekarUnitChoquardRadialProfile
  let R := pekarUnitDilationRadialProfile
  let ρ : ℝ → ℝ := fun s => q s * R s
  have hc : Continuous ρ := pekarUnitChoquardRadialProfile_continuous.mul
    pekarUnitDilationRadialProfile_contDiff.continuous
  have hdR := signed_radial_newton_drop ρ hc pekarUnitDilation_density_memLp_one
    pekarUnitDilation_density_memLp_three hr.le
  have hdq := signed_radial_newton_drop (fun s => q s ^ 2)
    (pekarUnitChoquardRadialProfile_continuous.pow 2)
    pekarUnitChoquardRadial_square_memLp_one pekarUnitChoquardRadial_square_memLp_three hr.le
  have hzeroR : (coulombPotential (fun y => (ρ ‖y‖ : ℂ)) 0).re =
      (pekarUnitChoquardPotential 0).re := by
    rw [coulombPotential_radial_zero ρ pekarUnitDilation_density_memLp_one
      pekarUnitDilation_density_memLp_three, Complex.ofReal_re]
    have he := pekarUnitDilationRadialProfile_sigma.2
    change 4 * Real.pi * (∫ s in Set.Ioi (0 : ℝ), s * q s * R s) = _ at he
    simpa only [ρ, mul_assoc] using he
  have hRreal := congrArg Complex.re hdR
  have hqreal := congrArg Complex.re hdq
  simp only [Complex.sub_re, Complex.ofReal_re] at hRreal hqreal
  rw [hzeroR] at hRreal
  rw [← unit_potential_density] at hqreal
  have hKR := finite_kernel_integral ρ hc r
  simp only [ρ, ← mul_assoc] at hKR
  have hKq := finite_kernel_integral (fun s => q s ^ 2)
    (pekarUnitChoquardRadialProfile_continuous.pow 2) r
  have h₁ := pekarUnitDilationRadialProfile_finite_moment 1 hr.le
  have h₂ := pekarUnitDilationRadialProfile_finite_moment 2 hr.le
  norm_num only [Nat.cast_ofNat, pow_one] at h₁ h₂
  rw [h₁, h₂] at hKR
  simp only [ρ, ← mul_assoc] at hRreal
  rw [hKR] at hRreal
  rw [hKq] at hqreal
  have hder := (pekarUnitChoquardRadialPotential_hasDerivAt hr).deriv
  change _ = pekarUnitChoquardRadialPotential r + r / 2 * deriv pekarUnitChoquardRadialPotential r
  rw [hder]
  change _ - pekarUnitChoquardRadialPotential r = _ at hqreal
  field_simp [hr.ne'] at hRreal hqreal ⊢
  have hRr := congrArg (fun z : ℝ => r * z) hRreal
  have hqr := congrArg (fun z : ℝ => r * z) hqreal
  nlinarith

end Spatial.Analysis
