import ExcitationUpperBound.Pekar.CompactGroundStateTransform

/-! The compact ground-state Euler test has exactly the original density
and mass pairings. These identities connect the local transform to a_u. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

private lemma groundProduct_graph_ae (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : CompactSchwartzTest) :
    (compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => r x • q.val x) := by
  rw [compactTestToSobolev_zeroth]
  filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.groundStateProduct r hr q)] with x hx
  exact hx.trans (CompactSchwartzTest.groundStateProduct_apply r hr q x)

private lemma groundEuler_graph_ae (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : CompactSchwartzTest) :
    (compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q)).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => ((r x * ‖q.val x‖ ^ 2 : ℝ) : ℂ)) := by
  rw [compactTestToSobolev_zeroth]
  exact CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.groundStateEulerTest r hr q)

private lemma groundState_cross_density_ae (u : SobolevWeakSpace 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : CompactSchwartzTest) :
    sobolevCrossDensity u (compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q)) =ᵐ[volume]
      sobolevCoulombDensity (compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)) := by
  filter_upwards [hu, groundEuler_graph_ae r hr q, groundProduct_graph_ae r hr q] with x hx hη hH
  unfold sobolevCrossDensity sobolevCoulombDensity
  rw [hx, hη, hH, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- The Euler test has precisely the trial's density, as ORIGINAL L² Riesz fields. -/
theorem groundState_crossDensityField (u : SobolevWeakSpace 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : CompactSchwartzTest) :
    sobolevCrossDensityField u (compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q)) =
      pekarDensityField (compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)) := by
  let E := compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q)
  let H := compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)
  let hc := (sobolevCrossDensity_memLp_sixFifths u E).ofReal (K := ℂ)
  let hd := (sobolevCoulombDensity_memLp_sixFifths H).ofReal (K := ℂ)
  change rieszDualSobolevOperator (hc.toLp (fun x => (sobolevCrossDensity u E x : ℂ))) =
    rieszDualSobolevOperator (hd.toLp (fun x => (sobolevCoulombDensity H x : ℂ)))
  apply congrArg rieszDualSobolevOperator
  apply Lp.ext
  filter_upwards [hc.coeFn_toLp, hd.coeFn_toLp, groundState_cross_density_ae u r hr hu q]
    with x hcx hdx he
  exact hcx.trans ((congrArg (fun t : ℝ => (t : ℂ)) he).trans hdx.symm)

private lemma ground_inner_self_real_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_self_ofReal_re (𝕜 := ℂ) x, ← norm_sq_eq_re_inner (𝕜 := ℂ) x]
  rfl

private lemma ground_mass_inner_eq
    (f E H : Spatial.OnePhonon) (r : Spatial.EuclideanSpace3 → ℝ)
    (q : Spatial.EuclideanSpace3 → ℂ)
    (hf : f =ᵐ[volume] (fun x => (r x : ℂ)))
    (hE : E =ᵐ[volume] (fun x => ((r x * ‖q x‖ ^ 2 : ℝ) : ℂ)))
    (hH : H =ᵐ[volume] (fun x => r x • q x)) :
    ⟪f, E⟫_ℂ = ⟪H, H⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hE, hH] with x hx hη hprod
  rw [hx, hη, hprod]
  have hself := ground_inner_self_real_norm (r x • q x : ℂ)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hself
  rw [hself, RCLike.inner_apply']
  change star (r x : ℂ) * ((r x * ‖q x‖ ^ 2 : ℝ) : ℂ) =
    (((r x) ^ 2 * ‖q x‖ ^ 2 : ℝ) : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private lemma ground_mass_pairing_of_ae
    (f E H : Spatial.OnePhonon) (r : Spatial.EuclideanSpace3 → ℝ)
    (q : Spatial.EuclideanSpace3 → ℂ)
    (hf : f =ᵐ[volume] (fun x => (r x : ℂ)))
    (hE : E =ᵐ[volume] (fun x => ((r x * ‖q x‖ ^ 2 : ℝ) : ℂ)))
    (hH : H =ᵐ[volume] (fun x => r x • q x)) :
    ⟪f, E⟫_ℂ = ((‖H‖ ^ 2 : ℝ) : ℂ) := by
  rw [ground_mass_inner_eq f E H r q hf hE hH]
  exact ground_inner_self_real_norm H

/-- The same compact Euler test also reproduces the ORIGINAL trial mass. -/
theorem groundState_mass_pairing (u : SobolevWeakSpace 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : CompactSchwartzTest) :
    ⟪u.val (SobolevMultiIndex.zero 1),
      (compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q)).val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ((‖(compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)).val
        (SobolevMultiIndex.zero 1)‖ ^ 2 : ℝ) : ℂ) :=
  ground_mass_pairing_of_ae (u.val (SobolevMultiIndex.zero 1))
    ((compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q)).val (SobolevMultiIndex.zero 1))
    ((compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)).val (SobolevMultiIndex.zero 1))
    r q.val hu (groundEuler_graph_ae r hr q) (groundProduct_graph_ae r hr q)

private lemma ground_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- Actual Euler stationarity tested with ψ|q|² converts the original form
into its kinetic difference, ready for the local ground-state identity. -/
theorem pekar_groundState_form_pairing (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : CompactSchwartzTest) :
    pekarElectronForm u (compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)) =
      sobolevGradientNorm (compactTestToSobolev 1 (CompactSchwartzTest.groundStateProduct r hr q)) ^ 2 -
      ⟪sobolevGradientCLM u, sobolevGradientCLM
        (compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q))⟫_ℝ := by
  have hs := pekar_minimizer_real_stationarity u hmass henergy
    (compactTestToSobolev 1 (CompactSchwartzTest.groundStateEulerTest r hr q))
  rw [groundState_crossDensityField u r hr hu q, groundState_mass_pairing u r hr hu q,
    Complex.ofReal_re] at hs
  rw [← ground_real_complex_inner, ← ground_real_complex_inner] at hs
  unfold pekarElectronForm
  linarith

end Spatial.Analysis
