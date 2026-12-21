import ExcitationUpperBound.Pekar.GroundStatePairings

/-! Integration of the actual compact ground-state transform. Weighted
quotient-gradient integrability is derived, not assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

private lemma integrated_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

private lemma ground_real_first_ae (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) (j : Fin 3) :
    u.val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => (fderiv ℝ r x (momentumAxis j) : ℂ)) := by
  have heq : pekarMinimizerRepresentative u = (fun x => (r x : ℂ)) :=
    continuous_eq_of_ae_eq_volume (continuous_pekarMinimizerRepresentative u)
      (Complex.ofRealCLM.continuous.comp hr.continuous)
      ((pekarMinimizerRepresentative_ae u hmass henergy).symm.trans hu)
  filter_upwards [pekarMinimizerRepresentative_first_ae u hmass henergy j] with x hx
  rw [heq] at hx
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hr.differentiable (by simp) x).hasFDerivAt)
  have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j)) hd.fderiv
  have he' : fderiv ℝ (fun y => (r y : ℂ)) x (momentumAxis j) =
      (fderiv ℝ r x (momentumAxis j) : ℂ) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using he
  exact hx.symm.trans he'

private lemma compact_graph_first_ae (φ : CompactSchwartzTest) (j : Fin 3) :
    (compactTestToSobolev 1 φ).val (sobolevFirstIndex j) =ᵐ[volume]
      ((CompactSchwartzTest.coordinateDerivative j φ).val : Spatial.EuclideanSpace3 → ℂ) := by
  rw [compactTestToSobolev_first_coordinate]
  exact CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ)

/-- Pairing the actual electron gradient with a compact test is the ordinary
integral of the corresponding real classical derivatives. -/
lemma pekar_classical_gradient_pairing (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (φ : CompactSchwartzTest) :
    Integrable (fun x => ∑ j : Fin 3, (fderiv ℝ r x (momentumAxis j)) *
      ((CompactSchwartzTest.coordinateDerivative j φ).val x).re) volume ∧
    ⟪sobolevGradientCLM u, sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℝ =
      ∫ x, ∑ j : Fin 3, (fderiv ℝ r x (momentumAxis j)) *
        ((CompactSchwartzTest.coordinateDerivative j φ).val x).re := by
  let f := fun j => u.val (sobolevFirstIndex j)
  let g := fun j => (compactTestToSobolev 1 φ).val (sobolevFirstIndex j)
  let A := fun j x => (fderiv ℝ r x (momentumAxis j)) *
    ((CompactSchwartzTest.coordinateDerivative j φ).val x).re
  have hAE (j : Fin 3) : (fun x => ⟪f j x, g j x⟫_ℝ) =ᵐ[volume] A j := by
    filter_upwards [ground_real_first_ae u hmass henergy r hr hu j,
      compact_graph_first_ae φ j] with x hx hy
    change ⟪u.val (sobolevFirstIndex j) x, (compactTestToSobolev 1 φ).val (sobolevFirstIndex j) x⟫_ℝ = _
    rw [hx, hy, integrated_real_complex_inner, RCLike.inner_apply']
    change (star (fderiv ℝ r x (momentumAxis j) : ℂ) *
      (CompactSchwartzTest.coordinateDerivative j φ).val x).re = _
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have hAi (j : Fin 3) : Integrable (A j) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (f j) (g j)).congr (hAE j)
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hAi j), ?_⟩
  rw [PiLp.inner_apply (𝕜 := ℝ)]
  change (∑ j : Fin 3, ⟪f j, g j⟫_ℝ) = ∫ x, ∑ j : Fin 3, A j x
  rw [integral_finsetSum Finset.univ (fun j _ => hAi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def (𝕜 := ℝ) (f j) (g j)]
  exact integral_congr_ae (hAE j)

private lemma compact_gradient_integral (φ : CompactSchwartzTest) :
    Integrable (fun x => ∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖ ^ 2) volume ∧
    (∫ x, ∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖ ^ 2) =
      sobolevGradientNorm (compactTestToSobolev 1 φ) ^ 2 := by
  let f := fun j => (compactTestToSobolev 1 φ).val (sobolevFirstIndex j)
  have hAE (j : Fin 3) : (fun x => ‖f j x‖ ^ 2) =ᵐ[volume]
      (fun x => ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖ ^ 2) := by
    filter_upwards [compact_graph_first_ae φ j] with x hx
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  have hi (j : Fin 3) : Integrable
      (fun x => ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖ ^ 2) volume :=
    ((Lp.memLp (f j)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr (hAE j)
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  have he (j : Fin 3) : (∫ x, ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖ ^ 2) = ‖f j‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ) (f j)]
    exact integral_congr_ae (hAE j).symm
  simp only [he]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

/-- The exact compact-test ground-state transform for the original electron
form. The weighted-gradient integral is genuinely integrable. -/
theorem pekar_compact_groundState_transform (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : CompactSchwartzTest) :
    Integrable (fun x => (r x) ^ 2 * ∑ j : Fin 3,
      ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2) volume ∧
    pekarElectronForm u (compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)) =
      ∫ x, (r x) ^ 2 * ∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2 := by
  let H := CompactSchwartzTest.groundStateProduct r hr q
  let E := CompactSchwartzTest.groundStateEulerTest r hr q
  let X := fun x => ∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j H).val x‖ ^ 2
  let Y := fun x => ∑ j : Fin 3, (fderiv ℝ r x (momentumAxis j)) *
    ((CompactSchwartzTest.coordinateDerivative j E).val x).re
  let Z := fun x => (r x) ^ 2 * ∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2
  obtain ⟨hXi, hXe⟩ := compact_gradient_integral H
  obtain ⟨hYi, hYe⟩ := pekar_classical_gradient_pairing u hmass henergy r hr hu E
  have hlocal (x : Spatial.EuclideanSpace3) : X x - Y x = Z x := by
    change (∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j H).val x‖ ^ 2) -
      (∑ j : Fin 3, (fderiv ℝ r x (momentumAxis j)) *
        ((CompactSchwartzTest.coordinateDerivative j E).val x).re) = _
    rw [← Finset.sum_sub_distrib]
    change (∑ j : Fin 3, (‖(CompactSchwartzTest.coordinateDerivative j H).val x‖ ^ 2 -
      (fderiv ℝ r x (momentumAxis j)) * ((CompactSchwartzTest.coordinateDerivative j E).val x).re)) =
      (r x) ^ 2 * ∑ j : Fin 3, ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => compact_groundState_directional_identity r hr q j x)
  have hZi : Integrable Z volume := (hXi.sub hYi).congr (Eventually.of_forall hlocal)
  refine ⟨hZi, ?_⟩
  have hform := pekar_groundState_form_pairing u hmass henergy r hr hu q
  change pekarElectronForm u (compactTestToSobolev 1 H) = ∫ x, Z x
  change pekarElectronForm u (compactTestToSobolev 1 H) =
    sobolevGradientNorm (compactTestToSobolev 1 H) ^ 2 -
      ⟪sobolevGradientCLM u, sobolevGradientCLM (compactTestToSobolev 1 E)⟫_ℝ at hform
  rw [hform, ← hXe, hYe, ← integral_sub hXi hYi]
  exact integral_congr_ae (Eventually.of_forall hlocal)

end Spatial.Analysis
