import ExcitationUpperBound.Pekar.Field.ChosenFieldTranslationDerivative
import ExcitationUpperBound.Pekar.QuarticEnergyNumerator
import ExcitationUpperBound.Pekar.Density.DensityMapContinuity

/-! Vanishing constrained quadratic variation along an actual normalized
constant-energy minimizer curve. It is derived from the literal quartic
identity and Euler cancellation, not from a spectral kernel assumption. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

private lemma orbit_real_inner_eq_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [InnerProductSpace ℂ H] (x y : H) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

lemma continuous_sobolevCrossDensityField_right (u : SobolevWeakSpace 1) :
    Continuous (sobolevCrossDensityField u) := by
  have he (h : SobolevWeakSpace 1) : sobolevCrossDensityField u h =
      (1 / 2 : ℝ) • (pekarDensityField (u + h) - pekarDensityField u - pekarDensityField h) := by
    have htwo : (2 : ℝ) • sobolevCrossDensityField u h =
        pekarDensityField (u + h) - pekarDensityField u - pekarDensityField h := by
      rw [pekarDensityField_add_expanded]
      abel
    rw [← htwo, smul_smul]
    norm_num
  have hfun : sobolevCrossDensityField u = (fun h =>
      (1 / 2 : ℝ) • (pekarDensityField (u + h) - pekarDensityField u - pekarDensityField h)) :=
    funext he
  rw [hfun]
  have hscalar : Continuous (fun _ : SobolevWeakSpace 1 => (1 / 2 : ℝ)) := continuous_const
  exact hscalar.smul
    (((continuous_pekarDensityField.comp
    (continuous_const.add continuous_id)).sub continuous_const).sub continuous_pekarDensityField)

private lemma continuous_orbit_quadratic (u : SobolevWeakSpace 1) :
    Continuous (fun h => pekarElectronVariationQuadratic u h -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2) := by
  have hc := continuous_sobolevCrossDensityField_right u
  have hq : Continuous (pekarElectronVariationQuadratic u) := by
    exact ((continuous_sobolevGradientNorm.pow 2).sub
      ((continuous_const.inner continuous_pekarDensityField).const_mul 2)).sub
        ((hc.norm.pow 2).const_mul 4)
  exact hq.sub ((((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous).norm.pow 2).const_mul
    (3 * pekarMassEnergy 1))

private lemma orbit_linear_euler (u z : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    pekarElectronVariationLinear u z = 6 * pekarMassEnergy 1 *
      ⟪u.val (SobolevMultiIndex.zero 1), z.val (SobolevMultiIndex.zero 1)⟫_ℝ := by
  have hs := pekar_minimizer_real_stationarity u hmass henergy z
  unfold pekarElectronVariationLinear
  rw [orbit_real_inner_eq_re, orbit_real_inner_eq_re, orbit_real_inner_eq_re]
  linarith

private lemma orbit_mass_affine (u z : SobolevWeakSpace 1) (t : ℝ) :
    ‖(u + t • z).val (SobolevMultiIndex.zero 1)‖ ^ 2 =
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        2 * t * ⟪u.val (SobolevMultiIndex.zero 1), z.val (SobolevMultiIndex.zero 1)⟫_ℝ +
        t ^ 2 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  change ‖u.val (SobolevMultiIndex.zero 1) + t • z.val (SobolevMultiIndex.zero 1)‖ ^ 2 = _
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- An actual differentiable minimizer curve has zero constrained quadratic
coefficient in its actual H¹ tangent direction. -/
theorem pekar_constant_energy_curve_quadratic_zero
    (u h : SobolevWeakSpace 1) (γ : ℝ → SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (h0 : γ 0 = u) (hγ : HasDerivAt γ h 0)
    (hγmass : ∀ t, ‖(γ t).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hγenergy : ∀ t, pekarElectronEnergy (γ t) = pekarMassEnergy 1) :
    pekarElectronVariationQuadratic u h -
      3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 0 := by
  let q : ℝ → SobolevWeakSpace 1 := fun t => t⁻¹ • (γ t - u)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 h) := by
    simpa only [zero_add, h0] using hγ.tendsto_slope_zero
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      pekarElectronVariationQuadratic u (q t) -
          3 * pekarMassEnergy 1 * ‖(q t).val (SobolevMultiIndex.zero 1)‖ ^ 2 =
        4 * t * ⟪sobolevCrossDensityField u (q t), pekarDensityField (q t)⟫_ℝ +
          t ^ 2 * ‖pekarDensityField (q t)‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using ht
    have hpath : u + t • q t = γ t := by
      dsimp [q]
      rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
      abel
    have he := pekarElectronEnergy_real_quartic u (q t) t
    rw [hpath, hγenergy t, henergy, orbit_linear_euler u (q t) hmass henergy] at he
    have hm := orbit_mass_affine u (q t) t
    rw [hpath, hγmass t, hmass] at hm
    have hm' := congrArg (fun a : ℝ => (3 * pekarMassEnergy 1) * a) hm
    have hz : t ^ 2 * (pekarElectronVariationQuadratic u (q t) -
        3 * pekarMassEnergy 1 * ‖(q t).val (SobolevMultiIndex.zero 1)‖ ^ 2 -
        4 * t * ⟪sobolevCrossDensityField u (q t), pekarDensityField (q t)⟫_ℝ -
        t ^ 2 * ‖pekarDensityField (q t)‖ ^ 2) = 0 := by
      nlinarith [he, hm']
    have hf := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 ht0)
    linarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ => ⟪sobolevCrossDensityField u (q t), pekarDensityField (q t)⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪sobolevCrossDensityField u h, pekarDensityField h⟫_ℝ) := by
    have hc : Continuous (fun z : SobolevWeakSpace 1 =>
        ⟪sobolevCrossDensityField u z, pekarDensityField z⟫_ℝ) :=
      (continuous_sobolevCrossDensityField_right u).inner (𝕜 := ℝ) continuous_pekarDensityField
    simpa only [Function.comp_def] using (hc.tendsto h).comp hq
  have hD : Tendsto (fun t : ℝ => ‖pekarDensityField (q t)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (‖pekarDensityField h‖ ^ 2)) := by
    simpa only [Function.comp_def, Pi.pow_apply] using
      ((continuous_pekarDensityField.norm.pow 2).tendsto h).comp hq
  have hr := ((ht.const_mul 4).mul hR).add ((ht.pow 2).mul hD)
  have hr0 : Tendsto (fun t : ℝ =>
      4 * t * ⟪sobolevCrossDensityField u (q t), pekarDensityField (q t)⟫_ℝ +
        t ^ 2 * ‖pekarDensityField (q t)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hr
  have hl : Tendsto (fun t : ℝ => pekarElectronVariationQuadratic u (q t) -
      3 * pekarMassEnergy 1 * ‖(q t).val (SobolevMultiIndex.zero 1)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (pekarElectronVariationQuadratic u h -
        3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2)) := by
    simpa only [Function.comp_def] using ((continuous_orbit_quadratic u).tendsto h |>.comp hq)
  have heq' : (fun t : ℝ =>
      4 * t * ⟪sobolevCrossDensityField u (q t), pekarDensityField (q t)⟫_ℝ +
        t ^ 2 * ‖pekarDensityField (q t)‖ ^ 2) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ => pekarElectronVariationQuadratic u (q t) -
        3 * pekarMassEnergy 1 * ‖(q t).val (SobolevMultiIndex.zero 1)‖ ^ 2) := by
    filter_upwards [heq] with t ht
    exact ht.symm
  exact tendsto_nhds_unique hl (hr0.congr' heq')

/-- The actual chosen spatial electron generators have vanishing constrained
quadratic variation, derived from the translation orbit's mass and energy. -/
theorem pekarOrbitSpatialGenerator_quadratic_zero (j : Fin 3) :
    pekarElectronVariationQuadratic pekarCenteredMinimizer (pekarOrbitSpatialGenerator j) -
      3 * pekarMassEnergy 1 * ‖(pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 0 := by
  have hγ : HasDerivAt (fun t : ℝ => sobolevTranslation 1 (t • momentumAxis j) pekarCenteredMinimizer)
      (pekarOrbitSpatialGenerator j) 0 := by
    have hg := (Classical.choose_spec exists_pekarCenteredMinimizer_spatial_generators).2
      j (0 : Spatial.EuclideanSpace3)
    change HasDerivAt (fun t : ℝ => sobolevTranslation 1 (0 + t • momentumAxis j) pekarCenteredMinimizer)
      (sobolevTranslation 1 0 (pekarOrbitSpatialGenerator j)) 0 at hg
    simpa only [zero_add, sobolevTranslation_zero] using hg
  apply pekar_constant_energy_curve_quadratic_zero _ _ _
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    (by simp only [zero_smul, sobolevTranslation_zero]) hγ
  · intro t
    rw [sobolevTranslation_coordinate, (lpTranslation 2 _).norm_map]
    exact pekarCenteredMinimizer_mass
  · intro t
    rw [pekarElectronEnergy_translation]
    exact pekarCenteredMinimizer_energy

end Spatial.Analysis
