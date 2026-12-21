import ExcitationUpperBound.Pekar.Electron.ElectronGap
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The actual bounded Hermitian electron form and its closed orthogonal H¹ domain. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

private theorem exists_electron_potential_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ B : ℝ, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖pekarCoulombPotential u x‖ ≤ B := by
  obtain ⟨C, _, hC⟩ := exists_pekar_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  exact ⟨C (SobolevMultiIndex.zero 2), Eventually.of_forall (hC (SobolevMultiIndex.zero 2))⟩

/-- The original actual multiplication map, now bundled as a bounded complex-linear map. -/
def pekarPotentialCLM (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
    (pekarCoulombPotential u) (pekarCoulombPotential_continuous u).measurable
    (Classical.choose_spec (exists_electron_potential_bound u hmass henergy))

lemma pekarPotentialCLM_apply (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (f : Spatial.OnePhonon) :
    pekarPotentialCLM u hmass henergy f = pekarPotentialMul u f := by
  apply Lp.ext
  exact (boundedMultiplier_ae (pekarCoulombPotential u)
    (pekarCoulombPotential_continuous u).measurable
    (Classical.choose_spec (exists_electron_potential_bound u hmass henergy)) f).symm.trans
      (by simpa only [smul_eq_mul] using (pekarPotentialMul_ae u f).symm)

lemma pekarPotentialCLM_hermitian (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (f g : Spatial.OnePhonon) :
    ⟪pekarPotentialCLM u hmass henergy f, g⟫_ℂ =
      ⟪f, pekarPotentialCLM u hmass henergy g⟫_ℂ := by
  rw [pekarPotentialCLM_apply, pekarPotentialCLM_apply,
    L2.inner_def (𝕜 := ℂ), L2.inner_def (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [pekarPotentialMul_ae u f, pekarPotentialMul_ae u g] with x hf hg
  rw [hf, hg, RCLike.inner_apply', RCLike.inner_apply', pekarCoulombPotential_eq_ofReal]
  let c : ℝ := (1 / (2 * Real.pi)) * ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y
  change (starRingEnd ℂ) ((c : ℂ) * f x) * g x = _
  rw [map_mul]
  have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [hc]
  ring

/-- The closed subspace of the original H¹ graph whose actual L² coordinate
is orthogonal to the ground state. -/
def pekarElectronOrthogonal (u : SobolevWeakSpace 1) : Submodule ℂ (SobolevWeakSpace 1) :=
  ((innerSL ℂ (u.val (SobolevMultiIndex.zero 1))).comp
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))).ker

lemma mem_pekarElectronOrthogonal (u h : SobolevWeakSpace 1) :
    h ∈ pekarElectronOrthogonal u ↔
      ⟪h.val (SobolevMultiIndex.zero 1), u.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
  change ⟪u.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 ↔ _
  exact inner_eq_zero_symm

lemma isClosed_pekarElectronOrthogonal (u : SobolevWeakSpace 1) :
    IsClosed (pekarElectronOrthogonal u : Set (SobolevWeakSpace 1)) :=
  ContinuousLinearMap.isClosed_ker _

/-- The exact complex electron form; the potential coefficient is the
original U=(2π)⁻¹ Cρ, and the multiplier is the actual 3e(1). -/
def pekarElectronSesq (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (h k : SobolevWeakSpace 1) : ℂ :=
  ⟪sobolevGradientCLM h, sobolevGradientCLM k⟫_ℂ -
    (3 * pekarMassEnergy 1 : ℝ) * ⟪h.val (SobolevMultiIndex.zero 1), k.val (SobolevMultiIndex.zero 1)⟫_ℂ -
    ⟪pekarPotentialCLM u hmass henergy (h.val (SobolevMultiIndex.zero 1)),
      k.val (SobolevMultiIndex.zero 1)⟫_ℂ

lemma pekarElectronSesq_add_left (u : SobolevWeakSpace 1) hmass henergy
    (h k z : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy (h + k) z =
      pekarElectronSesq u hmass henergy h z + pekarElectronSesq u hmass henergy k z := by
  simp only [pekarElectronSesq, map_add, inner_add_left]
  change _ - _ * ⟪h.val (SobolevMultiIndex.zero 1) + k.val (SobolevMultiIndex.zero 1), _⟫_ℂ -
    ⟪pekarPotentialCLM u hmass henergy (h.val (SobolevMultiIndex.zero 1) + k.val (SobolevMultiIndex.zero 1)), _⟫_ℂ = _
  rw [inner_add_left, map_add, inner_add_left]
  ring

lemma pekarElectronSesq_smul_left (u : SobolevWeakSpace 1) hmass henergy
    (h k : SobolevWeakSpace 1) (c : ℂ) :
    pekarElectronSesq u hmass henergy (c • h) k = star c * pekarElectronSesq u hmass henergy h k := by
  simp only [pekarElectronSesq, map_smul, inner_smul_left]
  change _ - _ * ⟪c • h.val (SobolevMultiIndex.zero 1), _⟫_ℂ -
    ⟪pekarPotentialCLM u hmass henergy (c • h.val (SobolevMultiIndex.zero 1)), _⟫_ℂ = _
  rw [inner_smul_left, map_smul, inner_smul_left]
  simp only [starRingEnd_apply]
  ring

lemma pekarElectronSesq_conj_symm (u : SobolevWeakSpace 1) hmass henergy
    (h k : SobolevWeakSpace 1) :
    star (pekarElectronSesq u hmass henergy k h) = pekarElectronSesq u hmass henergy h k := by
  simp only [pekarElectronSesq, star_sub, star_mul, inner_conj_symm,
    Complex.star_def, Complex.conj_ofReal]
  rw [← pekarPotentialCLM_hermitian]
  ring

private lemma sesq_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

lemma pekarElectronSesq_re_self (u : SobolevWeakSpace 1) hmass henergy
    (h : SobolevWeakSpace 1) :
    (pekarElectronSesq u hmass henergy h h).re = pekarElectronForm u h := by
  rw [pekarElectronForm_eq_potential, sesq_real_complex_inner]
  have hg := norm_sq_eq_re_inner (𝕜 := ℂ) (sobolevGradientCLM h)
  have hz := norm_sq_eq_re_inner (𝕜 := ℂ) (h.val (SobolevMultiIndex.zero 1))
  change ‖sobolevGradientCLM h‖ ^ 2 = (⟪sobolevGradientCLM h, sobolevGradientCLM h⟫_ℂ).re at hg
  change ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 =
    (⟪h.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re at hz
  simp only [pekarElectronSesq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, pekarPotentialCLM_apply]
  rw [← hg, ← hz, sobolevGradientCLM_norm]

end Spatial.Analysis
