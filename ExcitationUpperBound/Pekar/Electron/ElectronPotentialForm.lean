import ExcitationUpperBound.Pekar.IntegratedGroundStateTransform
import ExcitationUpperBound.Pekar.ComplexSmoothness

/-! The actual electron form is a bounded-potential form, hence continuous
on the original H¹ graph. This justifies its compact-core passage. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

private lemma potential_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

private lemma re_inner_pekarPotentialMul_self (u h : SobolevWeakSpace 1) :
    (⟪pekarPotentialMul u (h.val (SobolevMultiIndex.zero 1)), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (1 / (2 * Real.pi)) * realCoulombPairing (sobolevCoulombDensity h) (sobolevCoulombDensity u) := by
  let f := h.val (SobolevMultiIndex.zero 1)
  have he := Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) (pekarPotentialMul u f) f)
  change (∫ x, (⟪pekarPotentialMul u f x, f x⟫_ℂ).re) =
    (∫ x, ⟪pekarPotentialMul u f x, f x⟫_ℂ).re at he
  rw [L2.inner_def (𝕜 := ℂ) (pekarPotentialMul u f) f, ← he]
  calc
    _ = ∫ x, (1 / (2 * Real.pi)) * (sobolevCoulombDensity h x *
        ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y) := by
      apply integral_congr_ae
      filter_upwards [pekarPotentialMul_ae u f] with x hx
      change (⟪pekarPotentialMul u f x, f x⟫_ℂ).re = _
      rw [hx, RCLike.inner_apply', pekarCoulombPotential_eq_ofReal]
      change (star (((((1 / (2 * Real.pi)) *
        ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y : ℝ) : ℂ) * f x)) * f x).re =
        (1 / (2 * Real.pi)) * (‖f x‖ ^ 2 * ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y)
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := integral_const_mul _ _

/-- The Coulomb pairing is exactly the original bounded potential diagonal,
with the source factor two and U=(2π)^(-1) Cρ. -/
theorem pekar_density_potential_self (u h : SobolevWeakSpace 1) :
    2 * ⟪pekarDensityField u, pekarDensityField h⟫_ℝ =
      ⟪pekarPotentialMul u (h.val (SobolevMultiIndex.zero 1)), h.val (SobolevMultiIndex.zero 1)⟫_ℝ := by
  rw [potential_real_complex_inner, potential_real_complex_inner]
  have hp := re_inner_rieszRealDensityValue
    (sobolevCoulombDensity_memLp_one u) (sobolevCoulombDensity_memLp_three u)
    (sobolevCoulombDensity_memLp_one h) (sobolevCoulombDensity_memLp_three h)
  change (⟪pekarDensityField u, pekarDensityField h⟫_ℂ).re =
    (1 / (4 * Real.pi)) * realCoulombPairing (sobolevCoulombDensity u) (sobolevCoulombDensity h) at hp
  rw [realCoulombPairing_symm (sobolevCoulombDensity_memLp_one u)
    (sobolevCoulombDensity_memLp_three u) (sobolevCoulombDensity_memLp_one h)
    (sobolevCoulombDensity_memLp_three h)] at hp
  rw [hp, re_inner_pekarPotentialMul_self]
  field_simp [Real.pi_ne_zero]
  <;> ring

lemma pekarElectronForm_eq_potential (u h : SobolevWeakSpace 1) :
    pekarElectronForm u h = sobolevGradientNorm h ^ 2 -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      ⟪pekarPotentialMul u (h.val (SobolevMultiIndex.zero 1)), h.val (SobolevMultiIndex.zero 1)⟫_ℝ := by
  unfold pekarElectronForm
  rw [pekar_density_potential_self]

private lemma continuous_pekarPotentialMul_at_minimizer (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) : Continuous (pekarPotentialMul u) := by
  obtain ⟨C, _, hc⟩ := exists_pekar_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  have hb : ∀ᵐ x ∂volume, ‖pekarCoulombPotential u x‖ ≤ C (SobolevMultiIndex.zero 2) :=
    Eventually.of_forall (fun x => hc (SobolevMultiIndex.zero 2) x)
  let hm := (pekarCoulombPotential_continuous u).measurable
  let M : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
    boundedMultiplier (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
      (pekarCoulombPotential u) hm hb
  have heq : pekarPotentialMul u = (fun f : Spatial.OnePhonon => M f) := by
    funext f
    apply Lp.ext
    have hM : (fun x => pekarCoulombPotential u x * f x) =ᵐ[volume] M f := by
      simpa only [smul_eq_mul] using
        boundedMultiplier_ae (pekarCoulombPotential u) hm hb f
    exact (pekarPotentialMul_ae u f).trans hM
  rw [heq]
  exact M.continuous

/-- The original form is continuous in the original H¹ topology; no form
closure or density-map continuity is supplied as a hypothesis. -/
theorem continuous_pekarElectronForm (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) : Continuous (pekarElectronForm u) := by
  have hz : Continuous (fun h : SobolevWeakSpace 1 => h.val (SobolevMultiIndex.zero 1)) :=
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous
  have hp := continuous_pekarPotentialMul_at_minimizer u hmass henergy
  have hc : Continuous (fun h : SobolevWeakSpace 1 => sobolevGradientNorm h ^ 2 -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      ⟪pekarPotentialMul u (h.val (SobolevMultiIndex.zero 1)), h.val (SobolevMultiIndex.zero 1)⟫_ℝ) := by
    simpa only [Pi.sub_def, Pi.mul_def, Pi.pow_apply, Function.comp_def] using
      ((continuous_sobolevGradientNorm.pow 2).sub
        (continuous_const.mul (hz.norm.pow 2))).sub ((hp.comp hz).inner hz)
  have heq : pekarElectronForm u = (fun h : SobolevWeakSpace 1 => sobolevGradientNorm h ^ 2 -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      ⟪pekarPotentialMul u (h.val (SobolevMultiIndex.zero 1)), h.val (SobolevMultiIndex.zero 1)⟫_ℝ) :=
    funext (pekarElectronForm_eq_potential u)
  rw [heq]
  exact hc

/-- In particular, compact-core convergence preserves the actual form value. -/
theorem pekarElectronForm_tendsto_of_sobolev_tendsto (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (f : ℕ → SobolevWeakSpace 1) (hf : Tendsto f atTop (𝓝 h)) :
    Tendsto (fun n => pekarElectronForm u (f n)) atTop (𝓝 (pekarElectronForm u h)) :=
  ((continuous_pekarElectronForm u hmass henergy).tendsto h).comp hf

end Spatial.Analysis
