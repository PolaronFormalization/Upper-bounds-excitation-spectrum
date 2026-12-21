import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelNewton
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWeakFlux

/-! The literal normalized real linearized expression differs from the
homogeneous Volterra expression by the source's rank-one term 2σ(h)Q. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval ContDiff
namespace Spatial.Analysis

/-- The source σ(h), with its precise 4π coefficient. -/
def radialHomogeneousSigma (v : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ s in Set.Ioi (0 : ℝ), s * pekarUnitChoquardRadialProfile s * v s

/-- The actual ordinary normalized L₊ expression. No operator domain or
kernel property is included in this definition. -/
def pekarUnitLinearizedExpression (P : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  -spatialClassicalLaplacian (fun y => (P y : ℂ)) x + (P x : ℂ) -
    pekarUnitChoquardPotential x * (P x : ℂ) -
    2 * pekarUnitChoquardRepresentative x *
      coulombPotential (fun y => pekarUnitChoquardRepresentative y * (P y : ℂ)) x

/-- The source's homogeneous Volterra expression on the same function. -/
def pekarUnitHomogeneousExpression (P : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  -spatialClassicalLaplacian (fun y => (P y : ℂ)) x + (P x : ℂ) -
    pekarUnitChoquardPotential x * (P x : ℂ) +
    (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile
      (radialHomogeneousProfile P) ‖x‖ : ℂ)

private lemma radial_cross_density_ae (P : Spatial.EuclideanSpace3 → ℝ)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ))) :
    sobolevCrossDensity pekarUnitChoquard h =ᵐ[volume] (fun x =>
      pekarUnitChoquardRadialProfile ‖x‖ * radialHomogeneousProfile P ‖x‖) := by
  filter_upwards [pekarUnitChoquard_zeroth_ae, hh] with x hx hy
  change (star (pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x) *
    h.val (SobolevMultiIndex.zero 1) x).re = _
  rw [hx, hy, pekarUnitChoquardRepresentative_radial_profile,
    radialHomogeneousProfile_radial P hrad]
  have hs : star (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) =
      (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Signed radial H¹ data justify both σ and the exact ordinary L₊ rank-one
identity. The derivative expression is totalized; smoothness will only be
needed when asserting its weak/classical equation. -/
theorem pekarUnitLinearized_rank_one (P : Spatial.EuclideanSpace3 → ℝ)
    (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ))) :
    IntegrableOn (fun s : ℝ => s * pekarUnitChoquardRadialProfile s *
      radialHomogeneousProfile P s) (Set.Ioi 0) volume ∧
    ∀ x, pekarUnitLinearizedExpression P x = pekarUnitHomogeneousExpression P x -
      (2 * radialHomogeneousSigma (radialHomogeneousProfile P) : ℝ) •
        pekarUnitChoquardRepresentative x := by
  let q := pekarUnitChoquardRadialProfile
  let v := radialHomogeneousProfile P
  let ρ : ℝ → ℝ := fun s => q s * v s
  have hc : Continuous ρ := pekarUnitChoquardRadialProfile_continuous.mul
    (radialHomogeneousProfile_contDiff P hP).continuous
  have hae := radial_cross_density_ae P hrad h hh
  have h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume :=
    (memLp_congr_ae hae).mp (sobolevCrossDensity_memLp_one pekarUnitChoquard h)
  have h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume :=
    (memLp_congr_ae hae).mp (sobolevCrossDensity_memLp_three pekarUnitChoquard h)
  have hi := signed_radial_newton_first_integrable ρ hc h₁ h₃
  have hf : (fun s : ℝ => s * ρ s) = (fun s => s * q s * v s) := by
    funext s
    dsimp only [ρ]
    ring
  refine ⟨?_, ?_⟩
  · rw [hf] at hi
    exact hi
  intro x
  have hden : (fun y => pekarUnitChoquardRepresentative y * (P y : ℂ)) =
      (fun y : Spatial.EuclideanSpace3 => (ρ ‖y‖ : ℂ)) := by
    funext y
    rw [pekarUnitChoquardRepresentative_radial_profile, radialHomogeneousProfile_radial P hrad,
      ← Complex.ofReal_mul]
  have hd := signed_radial_newton_drop_spatial ρ hc h₁ h₃ x
  rw [coulombPotential_radial_zero ρ h₁ h₃] at hd
  rw [hf] at hd
  have hI : (∫ s in (0 : ℝ)..‖x‖, radialVolterraKernel ‖x‖ s * ρ s) =
      ∫ s in (0 : ℝ)..‖x‖, radialVolterraKernel ‖x‖ s * q s * v s := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [ρ]
    ring
  rw [hI] at hd
  unfold pekarUnitLinearizedExpression pekarUnitHomogeneousExpression
  rw [hden, pekarUnitChoquardRepresentative_radial_profile]
  change _ = _ - (2 * (4 * Real.pi * ∫ s in Set.Ioi (0 : ℝ), s * q s * v s) : ℝ) • (q ‖x‖ : ℂ)
  simp only [radialHomogeneousVolterraTerm, Complex.real_smul]
  push_cast at hd ⊢
  linear_combination (2 : ℂ) * (q ‖x‖ : ℂ) * hd

end Spatial.Analysis
