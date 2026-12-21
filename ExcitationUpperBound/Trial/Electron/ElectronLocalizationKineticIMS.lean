import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCompactCore
import Mathlib.MeasureTheory.Integral.Prod

/-! The outer Fubini step for the original Fock-valued compact-core kinetic IMS. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma compactFock_norm_sq
    (u : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (hu : Continuous u) (hs : HasCompactSupport u) :
    ‖compactFunctionL2 u hu hs‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂volume := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [compactFunctionL2_ae u hu hs] with x hx
  rw [hx]

private def electronLocalizationKineticJoint (L : ℝ) (j : Fin 3)
    (f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℝ :=
  ‖electronLocalizationCoefficient L p.1 p.2 • fderiv ℝ f p.2 (momentumAxis j) +
    electronLocalizationCoefficientDerivative L j p.1 p.2 • f p.2‖ ^ 2

private lemma electronLocalizationKineticJoint_integrable (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (electronLocalizationKineticJoint L j f)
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
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2) := electronLocalizationCoefficient_continuous L
  have hd : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficientDerivative L j p.1 p.2) := by
    unfold electronLocalizationCoefficientDerivative
    have harg : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        L⁻¹ • (p.2 - p.1)) := by fun_prop
    exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp harg)
  have hm : Measurable (electronLocalizationKineticJoint L j f) := by
    unfold electronLocalizationKineticJoint
    exact (((hc.smul (hdf.comp continuous_snd)).add
      (hd.smul (hf.continuous.comp continuous_snd))).norm.pow 2).measurable
  have hn (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
      0 ≤ electronLocalizationKineticJoint L j f p := sq_nonneg _
  have hi (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, ENNReal.ofReal (electronLocalizationKineticJoint L j f (y, x)) ∂volume) =
        ENNReal.ofReal (‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) := by
    obtain ⟨hint, heq⟩ := electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))
    change (∫⁻ y, ENNReal.ofReal (‖electronLocalizationCoefficient L y x •
      fderiv ℝ f x (momentumAxis j) + electronLocalizationCoefficientDerivative L j y x • f x‖ ^ 2) ∂volume) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun _ => sq_nonneg _)), heq]
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [hi]
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun z => sq_nonneg _))
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x =>
    add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))))).mp hR.hasFiniteIntegral

/-- Exact outer integrated kinetic IMS for a literal compact C¹ Fock-valued core.
The left side is the squared L² norm of the true localized derivative. -/
theorem electronLocalization_compactCore_kinetic_IMS (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ y : Spatial.EuclideanSpace3,
      ‖compactFunctionL2 (smoothTestAxisDerivative (electronLocalizationCoreValue L y f) j)
        (smoothTestAxisDerivative_continuous _ j (electronLocalizationCoreValue_contDiff L y hf))
        (strongPartial_hasCompactSupport
          (electronLocalizationCoreValue_hasCompactSupport L y hs)
          (smoothTest_hasStrongPartial _ j (electronLocalizationCoreValue_contDiff L y hf)))‖ ^ 2 ∂volume) =
      ‖compactFunctionL2 (smoothTestAxisDerivative f j)
        (smoothTestAxisDerivative_continuous f j hf)
        (strongPartial_hasCompactSupport hs (smoothTest_hasStrongPartial f j hf))‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
        ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 := by
  have hJ := electronLocalizationKineticJoint_integrable L hL j hf hs
  have hJ' : Integrable (Function.uncurry (fun y x =>
      electronLocalizationKineticJoint L j f (y,x)))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := hJ
  have hswap := integral_integral_swap hJ' 
  have hleft (y : Spatial.EuclideanSpace3) :
      ‖compactFunctionL2 (smoothTestAxisDerivative (electronLocalizationCoreValue L y f) j)
        (smoothTestAxisDerivative_continuous _ j (electronLocalizationCoreValue_contDiff L y hf))
        (strongPartial_hasCompactSupport
          (electronLocalizationCoreValue_hasCompactSupport L y hs)
          (smoothTest_hasStrongPartial _ j (electronLocalizationCoreValue_contDiff L y hf)))‖ ^ 2 =
        ∫ x, electronLocalizationKineticJoint L j f (y,x) ∂volume := by
    rw [compactFock_norm_sq]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => congrArg (fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2)
      (electronLocalizationCoreValue_fderiv L y hf j x))
  simp_rw [hleft]
  rw [hswap]
  have hcenter (x : Spatial.EuclideanSpace3) :=
    (electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))).2
  simp_rw [show ∀ x, (∫ y, electronLocalizationKineticJoint L j f (y,x) ∂volume) =
      ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖f x‖ ^ 2
      from fun x => hcenter x]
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
  have hnormD := compactFock_norm_sq (smoothTestAxisDerivative f j)
    (smoothTestAxisDerivative_continuous f j hf)
    (strongPartial_hasCompactSupport hs (smoothTest_hasStrongPartial f j hf))
  have hnormF := compactFock_norm_sq f hf.continuous hs
  rw [hnormD, hnormF]
  rfl

end Spatial.Analysis
