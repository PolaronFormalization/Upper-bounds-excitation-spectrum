import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticClosure
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate

/-! The exact compact-core derivative as one center-indexed L² vector,
constructed from the original joint product L² space. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private def kineticJointValue (L : ℝ) (j : Fin 3)
    (f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace :=
  electronLocalizationCoefficient L p.1 p.2 • fderiv ℝ f p.2 (momentumAxis j) +
    electronLocalizationCoefficientDerivative L j p.1 p.2 • f p.2

private lemma kineticJointValue_continuous (L : ℝ) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) : Continuous (kineticJointValue L j f) := by
  have hdf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2) := electronLocalizationCoefficient_continuous L
  have hd : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficientDerivative L j p.1 p.2) := by
    unfold electronLocalizationCoefficientDerivative
    have harg : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        L⁻¹ • (p.2 - p.1)) := by fun_prop
    exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp harg)
  exact (hc.smul (hdf.comp continuous_snd)).add
    (hd.smul (hf.continuous.comp continuous_snd))

private lemma kineticJointValue_integrable_sq (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖kineticJointValue L j f p‖ ^ 2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hdf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hds : HasCompactSupport (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hs.fderiv_apply ℝ (momentumAxis j)
  have hdi : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2) volume :=
    (hdf.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2)
      exact hds.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖f x‖ ^ 2)
      exact hs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  have hR : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) volume :=
    hdi.add (hfi.const_mul C)
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖kineticJointValue L j f p‖ ^ 2) := ((kineticJointValue_continuous L j hf).norm.pow 2).measurable
  have hi (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, ENNReal.ofReal (‖kineticJointValue L j f (y,x)‖ ^ 2) ∂volume) =
        ENNReal.ofReal (‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) := by
    obtain ⟨hint, heq⟩ := electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))
    change (∫⁻ y, ENNReal.ofReal (‖electronLocalizationCoefficient L y x •
      fderiv ℝ f x (momentumAxis j) + electronLocalizationCoefficientDerivative L j y x • f x‖ ^ 2) ∂volume) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun _ => sq_nonneg _)), heq]
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [hi]
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun z => sq_nonneg _))
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x =>
    add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))))).mp hR.hasFiniteIntegral

private lemma kineticJointValue_memLp (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    MemLp (kineticJointValue L j f) 2
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    (kineticJointValue_continuous L j hf).aestronglyMeasurable).mpr
    (kineticJointValue_integrable_sq L hL j hf hs)

/-- The compact-core derivative as an actual L² function of the localization
center, with each fiber an original ElectronPhononSpace vector. -/
def electronLocalizationCoreCenterDerivative (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Spatial.Bosons.productUnitary
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3)).symm
      ((kineticJointValue_memLp L hL j hf hs).toLp (kineticJointValue L j f))

/-- The center-indexed derivative is the actual original coordinate momentum
graph output at almost every localization center. -/
theorem electronLocalizationCoreCenterDerivative_graph_ae (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y (compactFunctionL2 f hf.continuous hs),
        (-Complex.I) • electronLocalizationCoreCenterDerivative L hL j hf hs y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  let d := electronLocalizationCoreCenterDerivative L hL j hf hs
  have hsec := Spatial.Bosons.productUnitary_sections
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3) d
  have hjoint := (kineticJointValue_memLp L hL j hf hs).coeFn_toLp
  have hsections := Measure.ae_ae_of_ae_prod hjoint
  filter_upwards [hsec, hsections] with y hy hky
  obtain ⟨e, he, hg⟩ := electronLocalization_compactCore_momentum_graph L y hf hs j
  have hp : Spatial.Bosons.productUnitary
      (E := Spatial.Bosons.BosonicFockSpace)
      (volume : Measure Spatial.EuclideanSpace3)
      (volume : Measure Spatial.EuclideanSpace3) d =
      (kineticJointValue_memLp L hL j hf hs).toLp (kineticJointValue L j f) := by
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have hde : d y = e := by
    apply Lp.ext
    filter_upwards [hy, hky, he] with x h₁ h₂ h₃
    rw [hp] at h₁
    exact h₁.symm.trans (h₂.trans h₃.symm)
  rw [hde]
  exact hg

/-- Exact squared norm of the center-indexed compact derivative, in the
original iterated electron–phonon L² space. -/
theorem electronLocalizationCoreCenterDerivative_norm_sq (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ‖electronLocalizationCoreCenterDerivative L hL j hf hs‖ ^ 2 =
      (∫ x, ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 ∂volume) +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
        ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 := by
  let U := Spatial.Bosons.productUnitary
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3)
  let d := electronLocalizationCoreCenterDerivative L hL j hf hs
  let G := kineticJointValue L j f
  have hG := kineticJointValue_memLp L hL j hf hs
  have hGi := kineticJointValue_integrable_sq L hL j hf hs
  have hnorm : ‖d‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    calc
      ‖d‖ ^ 2 = ‖U d‖ ^ 2 := by rw [U.norm_map]
      _ = ‖hG.toLp G‖ ^ 2 := by
        change ‖U (U.symm (hG.toLp G))‖ ^ 2 = _
        rw [U.apply_symm_apply]
      _ = _ := by
        rw [l2_norm_sq (𝕜 := ℂ)]
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp] with p hp
        rw [hp]
  rw [hnorm]
  rw [integral_prod_symm _ hGi]
  have hcenter (x : Spatial.EuclideanSpace3) :=
    (electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))).2
  have houter :
      (∫ x, ∫ y, ‖G (y,x)‖ ^ 2 ∂volume ∂volume) =
      ∫ x, (‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖f x‖ ^ 2) ∂volume := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      simpa only [G, kineticJointValue] using hcenter x)
  rw [houter]
  have hD : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDs : HasCompactSupport (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hs.fderiv_apply ℝ (momentumAxis j)
  have hDi : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2) volume :=
    (hD.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2)
      exact hDs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖f x‖ ^ 2)
      exact hs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  rw [integral_add hDi (hfi.const_mul _), integral_const_mul]
  have hnormF : ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 =
      ∫ x, ‖f x‖ ^ 2 ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [compactFunctionL2_ae f hf.continuous hs] with x hx
    rw [hx]
  rw [hnormF]


end Spatial.Analysis
