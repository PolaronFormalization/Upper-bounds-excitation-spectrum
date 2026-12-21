import ExcitationUpperBound.Analysis.Potential.NewtonRadialFormula
import ExcitationUpperBound.Pekar.Radial.RadialSymmetry

/-! Newton's formula for the actual Pekar minimizer centered at its literal
barycenter. The coefficient in the original Euler potential is `1/(2π)`,
so the radial coefficient is exactly `2`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace ENNReal Interval
namespace Spatial.Analysis

def pekarRadialElectronProfile (u : SobolevRealWeakSpace 1) (r : ℝ) : ℝ :=
  (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
    (r • momentumAxis 2 + pekarMinimizerBarycenter u)).re

def pekarRadialDensityProfile (u : SobolevRealWeakSpace 1) (r : ℝ) : ℝ :=
  pekarRadialElectronProfile u r ^ 2

def pekarRadialPotentialProfile (u : SobolevRealWeakSpace 1) (r : ℝ) : ℝ :=
  (pekarCoulombPotential (SobolevRealWeakSpace.toComplex u)
    (r • momentumAxis 2 + pekarMinimizerBarycenter u)).re

lemma pekarRadialElectronProfile_continuous (u : SobolevRealWeakSpace 1) :
    Continuous (pekarRadialElectronProfile u) := by
  have hp : Continuous (fun r : ℝ => r • momentumAxis 2 + pekarMinimizerBarycenter u) :=
    (continuous_id.smul continuous_const).add continuous_const
  exact Complex.continuous_re.comp
    ((continuous_pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)).comp hp)

lemma pekarRadialDensityProfile_continuous (u : SobolevRealWeakSpace 1) :
    Continuous (pekarRadialDensityProfile u) :=
  (pekarRadialElectronProfile_continuous u).pow 2

lemma pekarRadialDensityProfile_nonneg (u : SobolevRealWeakSpace 1) (r : ℝ) :
    0 ≤ pekarRadialDensityProfile u r := sq_nonneg _

lemma pekarRadialElectronProfile_pos (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) (r : ℝ) :
    0 < pekarRadialElectronProfile u r :=
  pekarMinimizerRepresentative_re_pos (SobolevRealWeakSpace.toComplex u) hmass
    (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)) hpos _

lemma pekarRadialDensityProfile_pos (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) (r : ℝ) :
    0 < pekarRadialDensityProfile u r := sq_pos_of_pos (pekarRadialElectronProfile_pos u hmass hpos r)

lemma pekarRadialElectronProfile_contDiff (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    ContDiff ℝ ∞ (pekarRadialElectronProfile u) := by
  have hreal := SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)
  have hs := (pekar_real_minimizer_smooth (SobolevRealWeakSpace.toComplex u) hmass henergy hreal).1
  have hp : ContDiff ℝ ∞ (fun r : ℝ => r • momentumAxis 2 + pekarMinimizerBarycenter u) :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  exact Complex.reCLM.contDiff.comp (hs.comp hp)

lemma pekarRadialDensityProfile_eq_density (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) (r : ℝ) :
    pekarRadialDensityProfile u r = pekarMinimizerDensityRepresentative u
      (r • momentumAxis 2 + pekarMinimizerBarycenter u) := by
  let z := pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
    (r • momentumAxis 2 + pekarMinimizerBarycenter u)
  have hi : z.im = 0 := pekarMinimizerRepresentative_im (SobolevRealWeakSpace.toComplex u) hmass
    (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)) hpos _
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
  change z.re ^ 2 = ‖z‖ ^ 2
  calc
    _ = ‖(z.re : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = _ := congrArg (fun w : ℂ => ‖w‖ ^ 2) he.symm

lemma pekarMinimizerDensity_centered_radial (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) :
    pekarMinimizerDensityRepresentative u (x + pekarMinimizerBarycenter u) =
      pekarRadialDensityProfile u ‖x‖ := by
  have hr : ‖(x + pekarMinimizerBarycenter u) - pekarMinimizerBarycenter u‖ =
      ‖(‖x‖ • momentumAxis 2 + pekarMinimizerBarycenter u) - pekarMinimizerBarycenter u‖ := by
    rw [add_sub_cancel_right, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (norm_nonneg x), momentumAxis_norm, mul_one]
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (pekarMinimizerRepresentative_radial u hmass henergy hpos _ _ hr)
  exact he.trans (pekarRadialDensityProfile_eq_density u hmass hpos ‖x‖).symm

private lemma canonical_density_ae (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u) =ᵐ[volume]
      pekarMinimizerDensityRepresentative u := by
  filter_upwards [pekarMinimizerRepresentative_ae (SobolevRealWeakSpace.toComplex u) hmass henergy] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx

private lemma radialDensity_memLp (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {p : ENNReal} (hp : MemLp (sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u)) p volume) :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarRadialDensityProfile u ‖x‖) p volume := by
  have hh := (hp.ae_eq (canonical_density_ae u hmass henergy)).comp_measurePreserving
    (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) (pekarMinimizerBarycenter u))
  exact hh.ae_eq (Eventually.of_forall (fun x => pekarMinimizerDensity_centered_radial u hmass henergy hpos x))

theorem pekarRadialDensityProfile_memLp_one (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarRadialDensityProfile u ‖x‖) 1 volume :=
  radialDensity_memLp u hmass henergy hpos (sobolevCoulombDensity_memLp_one _)

theorem pekarRadialDensityProfile_memLp_three (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarRadialDensityProfile u ‖x‖) 3 volume :=
  radialDensity_memLp u hmass henergy hpos (sobolevCoulombDensity_memLp_three _)

theorem pekarCoulombPotential_centered_radial (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) :
    pekarCoulombPotential (SobolevRealWeakSpace.toComplex u) (x + pekarMinimizerBarycenter u) =
      (1 / (2 * Real.pi) : ℂ) *
        coulombPotential (fun y => (pekarRadialDensityProfile u ‖y‖ : ℂ)) x := by
  let m := pekarMinimizerBarycenter u
  have hrep : coulombPotential
      (fun y => (sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u) y : ℂ)) (x + m) =
      coulombPotential (fun y => (pekarMinimizerDensityRepresentative u y : ℂ)) (x + m) := by
    unfold coulombPotential
    apply integral_congr_ae
    filter_upwards [canonical_density_ae u hmass henergy] with y hy
    simp only [hy]
  change (1 / (2 * Real.pi) : ℂ) *
    coulombPotential (fun y => (sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u) y : ℂ)) (x + m) = _
  rw [hrep]
  apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z)
  have ht := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) m).integral_comp
    (Homeomorph.addRight m).measurableEmbedding
    (fun y : Spatial.EuclideanSpace3 => (‖x + m - y‖⁻¹ : ℂ) *
      (pekarMinimizerDensityRepresentative u y : ℂ))
  unfold coulombPotential
  calc
    _ = ∫ y : Spatial.EuclideanSpace3, (‖x + m - (y + m)‖⁻¹ : ℂ) *
        (pekarMinimizerDensityRepresentative u (y + m) : ℂ) := ht.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hv : x + m - (y + m) = x - y := by abel
      rw [hv, pekarMinimizerDensity_centered_radial u hmass henergy hpos]

theorem pekarRadialPotentialProfile_newton (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    pekarRadialPotentialProfile u r = 2 *
      ((∫ s in (0 : ℝ)..r, s ^ 2 * pekarRadialDensityProfile u s) / r +
        ∫ s in Ioi r, s * pekarRadialDensityProfile u s) := by
  have hn : ‖r • momentumAxis 2‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, momentumAxis_norm, mul_one]
  have hx : r • momentumAxis 2 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  rw [pekarRadialPotentialProfile, pekarCoulombPotential_centered_radial u hmass henergy hpos,
    pekar_scaled_coulombPotential_radial_newton _
      (pekarRadialDensityProfile_memLp_one u hmass henergy hpos)
      (pekarRadialDensityProfile_memLp_three u hmass henergy hpos) _ hx,
    Complex.ofReal_re, hn,
    newton_radial_kernel_split (pekarRadialDensityProfile_continuous u).measurable
      (fun s _ => pekarRadialDensityProfile_nonneg u s)
      (pekarRadialDensityProfile_memLp_one u hmass henergy hpos) hr]

end Spatial.Analysis
