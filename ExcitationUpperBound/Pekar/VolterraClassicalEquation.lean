import ExcitationUpperBound.Pekar.VolterraRepresentative
import ExcitationUpperBound.Analysis.Coherent.ClassicalRealLaplacian

/-! The normalized profile's ODE gives the genuine all-point ordinary
elliptic equation on E3. The origin is handled by continuity, not omitted
from the PDE asserted here. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

lemma pekarVolterraProfile_second_equation (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (pekarVolterraProfile u)) r + 2 / r * deriv (pekarVolterraProfile u) r =
      radialVolterraNonlinearity (pekarVolterraProfile u) r := by
  have hq' := (contDiff_infty_iff_deriv.mp (pekarVolterraProfile_contDiff u hmass henergy)).2
  have hd := ((hasDerivAt_id r).pow 2).mul (((hq'.differentiable (by simp)) r).hasDerivAt)
  have he := hd.unique (pekarVolterraProfile_flux_hasDerivAt u hmass henergy hpos hr)
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc
    r ^ 2 * (deriv (deriv (pekarVolterraProfile u)) r +
        2 / r * deriv (pekarVolterraProfile u) r) =
        2 * r * deriv (pekarVolterraProfile u) r +
          r ^ 2 * deriv (deriv (pekarVolterraProfile u)) r := by
      field_simp [hr.ne']
      <;> ring
    _ = _ := he

lemma pekarVolterraPotential_norm_continuous (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    Continuous (fun x : Spatial.EuclideanSpace3 =>
      radialVolterraPotential (pekarVolterraProfile u) ‖x‖) := by
  change Continuous (radialVolterraPotential (pekarVolterraProfile u) ∘
    (norm : Spatial.EuclideanSpace3 → ℝ))
  exact (radialVolterraPotential_continuousOn _
    (pekarVolterraProfile_contDiff u hmass henergy).continuous).comp_continuous continuous_norm
      (fun x => norm_nonneg x)

/-- Actual all-point normalized PDE, including the original spatial origin. -/
theorem pekarVolterraRepresentative_classical_equation (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) :
    -spatialClassicalLaplacian (pekarVolterraRepresentative u) x + pekarVolterraRepresentative u x =
      ((2 - radialVolterraPotential (pekarVolterraProfile u) ‖x‖ : ℝ) : ℂ) *
        pekarVolterraRepresentative u x := by
  have hrep := pekarVolterraRepresentative_contDiff u hmass henergy
  have hfn : pekarVolterraRepresentative u = fun y : Spatial.EuclideanSpace3 =>
      (pekarVolterraProfile u ‖y‖ : ℂ) :=
    funext (pekarVolterraRepresentative_radial u hmass henergy hpos)
  have hreal : ContDiff ℝ ∞ (fun y : Spatial.EuclideanSpace3 => pekarVolterraProfile u ‖y‖) := by
    have he : (fun y : Spatial.EuclideanSpace3 => (pekarVolterraRepresentative u y).re) =
        fun y => pekarVolterraProfile u ‖y‖ := by
      funext y
      rw [pekarVolterraRepresentative_radial u hmass henergy hpos, Complex.ofReal_re]
    rw [← he]
    exact Complex.reCLM.contDiff.comp hrep
  have hae : (fun y : Spatial.EuclideanSpace3 =>
      -spatialClassicalLaplacian (pekarVolterraRepresentative u) y + pekarVolterraRepresentative u y)
      =ᵐ[volume] fun y => ((2 - radialVolterraPotential (pekarVolterraProfile u) ‖y‖ : ℝ) : ℂ) *
        pekarVolterraRepresentative u y := by
    filter_upwards [show ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3), y ≠ 0 by
      exact ae_iff.mpr (by simp)] with y hy
    have hLap : spatialClassicalLaplacian (pekarVolterraRepresentative u) y =
        (radialVolterraNonlinearity (pekarVolterraProfile u) ‖y‖ : ℂ) := by
      rw [hfn, spatialClassicalLaplacian_ofReal _ hreal,
        pekarRadialComposition_laplacian _ (pekarVolterraProfile_contDiff u hmass henergy) y hy,
        pekarVolterraProfile_second_equation u hmass henergy hpos (norm_pos_iff.mpr hy)]
    rw [hLap, pekarVolterraRepresentative_radial u hmass henergy hpos]
    unfold radialVolterraNonlinearity
    push_cast
    ring
  have hleft : Continuous (fun y : Spatial.EuclideanSpace3 =>
      -spatialClassicalLaplacian (pekarVolterraRepresentative u) y + pekarVolterraRepresentative u y) :=
    (spatialClassicalLaplacian_continuous hrep).neg.add hrep.continuous
  have hright : Continuous (fun y : Spatial.EuclideanSpace3 =>
      ((2 - radialVolterraPotential (pekarVolterraProfile u) ‖y‖ : ℝ) : ℂ) * pekarVolterraRepresentative u y) :=
    (Complex.ofRealCLM.continuous.comp
      (continuous_const.sub (pekarVolterraPotential_norm_continuous u hmass henergy))).mul hrep.continuous
  exact congrFun (continuous_eq_of_ae_eq_volume hleft hright hae) x

end Spatial.Analysis
