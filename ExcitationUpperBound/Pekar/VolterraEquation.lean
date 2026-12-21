import ExcitationUpperBound.Pekar.VolterraProfile
import ExcitationUpperBound.Analysis.Radial.RadialVolterraScaling

/-! The genuinely normalized Pekar profile satisfies the exact source
Volterra ODE, with no solution-dependent multiplier left unaccounted for. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma pekarVolterraProfile_hasDerivAt (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) (r : ℝ) :
    HasDerivAt (pekarVolterraProfile u)
      ((Real.sqrt (1 / (2 * Real.pi)) * pekarVolterraScale u ^ 2) *
        (deriv (pekarRadialElectronProfile u) (pekarVolterraScale u * r) * pekarVolterraScale u)) r := by
  let t := pekarVolterraScale u
  let A : ℝ := Real.sqrt (1 / (2 * Real.pi)) * t ^ 2
  have hdQ := (((pekarRadialElectronProfile_contDiff u hmass henergy).differentiable
    (by simp)) (t * r)).hasDerivAt
  have hi : HasDerivAt (fun s : ℝ => t * s) t r := hasDerivAt_const_mul t
  have hcomp : HasDerivAt (fun s : ℝ => pekarRadialElectronProfile u (t * s))
      (deriv (pekarRadialElectronProfile u) (t * r) * t) r := by
    exact hdQ.comp r hi
  have hd : HasDerivAt (fun s : ℝ => A * pekarRadialElectronProfile u (t * s))
      (A * (deriv (pekarRadialElectronProfile u) (t * r) * t)) r :=
    (hasDerivAt_const_mul A).comp r hcomp
  exact hd

lemma pekarVolterraProfile_deriv_zero (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    deriv (pekarVolterraProfile u) 0 = 0 := by
  rw [(pekarVolterraProfile_hasDerivAt u hmass henergy 0).deriv, mul_zero,
    pekarRadialElectronProfile_deriv_zero u hmass henergy hpos]
  ring

lemma pekarVolterraProfile_potential (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraPotential (pekarVolterraProfile u) r =
      pekarVolterraScale u ^ 2 * (pekarRadialPotentialProfile u 0 -
        pekarRadialPotentialProfile u (pekarVolterraScale u * r)) := by
  let t := pekarVolterraScale u
  have ht := pekarVolterraScale_pos u hmass henergy hpos
  have hc : Real.sqrt (1 / (2 * Real.pi)) ^ 2 = (1 / (2 * Real.pi) : ℝ) :=
    Real.sq_sqrt (by positivity)
  change radialVolterraPotential (fun s =>
    (Real.sqrt (1 / (2 * Real.pi)) * t ^ 2) * pekarRadialElectronProfile u (t * s)) r = _
  rw [radialVolterraPotential_scale_nonneg _ _ t r ht hr,
    pekarRadialElectronProfile_volterraPotential u hmass henergy hpos (mul_nonneg ht.le hr)]
  rw [mul_pow, hc]
  change _ = t ^ 2 * (pekarRadialPotentialProfile u 0 - pekarRadialPotentialProfile u (t * r))
  field_simp [ht.ne', Real.pi_ne_zero]
  <;> ring

/-- The actual normalized minimizer profile solves (r²q')'=r²(W[q]−1)q. -/
theorem pekarVolterraProfile_flux_hasDerivAt (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s ^ 2 * deriv (pekarVolterraProfile u) s)
      (r ^ 2 * radialVolterraNonlinearity (pekarVolterraProfile u) r) r := by
  let t := pekarVolterraScale u
  let A : ℝ := Real.sqrt (1 / (2 * Real.pi)) * t ^ 2
  have ht : 0 < t := pekarVolterraScale_pos u hmass henergy hpos
  have hderiv (s : ℝ) : deriv (pekarVolterraProfile u) s =
      A * (deriv (pekarRadialElectronProfile u) (t * s) * t) :=
    (pekarVolterraProfile_hasDerivAt u hmass henergy s).deriv
  have he : (fun s : ℝ => s ^ 2 * deriv (pekarVolterraProfile u) s) =
      fun s => (A / t) * ((t * s) ^ 2 * deriv (pekarRadialElectronProfile u) (t * s)) := by
    funext s
    rw [hderiv]
    field_simp [ht.ne']
    <;> ring
  have hdQ := pekarRadialElectronProfile_flux_hasDerivAt u hmass henergy hpos (mul_pos ht hr)
  have hd := (hdQ.comp r ((hasDerivAt_id r).const_mul t)).const_mul (A / t)
  change HasDerivAt (fun s : ℝ => (A / t) *
    ((t * s) ^ 2 * deriv (pekarRadialElectronProfile u) (t * s))) _ r at hd
  rw [← he] at hd
  have hnorm := pekarVolterraScale_normalization u hmass henergy hpos
  have hW := pekarVolterraProfile_potential u hmass henergy hpos hr.le
  have hcoeff : radialVolterraPotential (pekarVolterraProfile u) r - 1 =
      t ^ 2 * (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u (t * r)) := by
    change t ^ 2 * (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u 0) = -1 at hnorm
    rw [hW]
    change t ^ 2 * (pekarRadialPotentialProfile u 0 - pekarRadialPotentialProfile u (t * r)) - 1 = _
    nlinarith [hnorm]
  convert hd using 1
  unfold radialVolterraNonlinearity
  rw [hcoeff]
  change r ^ 2 * (t ^ 2 * (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u (t * r)) *
    (A * pekarRadialElectronProfile u (t * r))) = _
  field_simp [ht.ne']
  <;> ring

end Spatial.Analysis
