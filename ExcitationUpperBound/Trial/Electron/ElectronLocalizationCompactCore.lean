import ExcitationUpperBound.Trial.Electron.ElectronLocalizationMass
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticCenter
import StrongCoupling.Spatial.Fock.WeylDerivative

/-! Literal localized compact C¹ Fock-valued functions, their actual original
L² classes, and momentum-graph derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

lemma electronLocalizationCoefficient_contDiff (L : ℝ) (y : Spatial.EuclideanSpace3) :
    ContDiff ℝ ∞ (electronLocalizationCoefficient L y) := by
  unfold electronLocalizationCoefficient
  have harg : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 => L⁻¹ • (x - y)) := by fun_prop
  exact contDiff_const.mul (electronLocalizationProfile_contDiff.comp harg)

/-- The literal pointwise localized compact-core function. -/
def electronLocalizationCoreValue (L : ℝ) (y : Spatial.EuclideanSpace3)
    (f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (x : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonicFockSpace :=
  electronLocalizationCoefficient L y x • f x

lemma electronLocalizationCoreValue_contDiff (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (electronLocalizationCoreValue L y f) := by
  have hc : ContDiff ℝ 1 (electronLocalizationCoefficient L y) :=
    (electronLocalizationCoefficient_contDiff L y).of_le (by simp)
  exact hc.smul hf

lemma electronLocalizationCoreValue_hasCompactSupport (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hs : HasCompactSupport f) :
    HasCompactSupport (electronLocalizationCoreValue L y f) := by
  apply hs.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hx
  change electronLocalizationCoefficient L y x • f x = 0
  rw [hf₀, smul_zero]

/-- The genuine product derivative, with the scalar derivative already verified. -/
lemma electronLocalizationCoreValue_fderiv (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hf : ContDiff ℝ 1 f)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (electronLocalizationCoreValue L y f) x (momentumAxis j) =
      electronLocalizationCoefficient L y x • fderiv ℝ f x (momentumAxis j) +
        electronLocalizationCoefficientDerivative L j y x • f x := by
  have hc : DifferentiableAt ℝ (electronLocalizationCoefficient L y) x :=
    (electronLocalizationCoefficient_contDiff L y).differentiable (by simp) x
  have hd := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] Spatial.Bosons.BosonicFockSpace =>
    T (momentumAxis j)) (fderiv_fun_smul hc (hf.differentiable (by norm_num) x))
  change (fderiv ℝ (fun z : Spatial.EuclideanSpace3 => electronLocalizationCoefficient L y z • f z) x)
    (momentumAxis j) = _
  simpa only [ContinuousLinearMap.add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, electronLocalizationCoefficient_fderiv] using hd

/-- The existing localization CLM agrees with the actual compact-core L² class. -/
lemma electronLocalization_compactCore_eq (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    electronLocalization L y (compactFunctionL2 f hf.continuous hs) =
      compactFunctionL2 (electronLocalizationCoreValue L y f)
        (electronLocalizationCoreValue_contDiff L y hf).continuous
        (electronLocalizationCoreValue_hasCompactSupport L y hs) := by
  apply Lp.ext
  filter_upwards [electronLocalization_ae L y (compactFunctionL2 f hf.continuous hs),
    compactFunctionL2_ae f hf.continuous hs,
    compactFunctionL2_ae (electronLocalizationCoreValue L y f)
      (electronLocalizationCoreValue_contDiff L y hf).continuous
      (electronLocalizationCoreValue_hasCompactSupport L y hs)] with x hl hf₀ hg₀
  rw [hl, hg₀, hf₀]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ)
    (electronLocalizationCoefficient L y x) (f x)).symm

/-- All original momentum-coordinate graph derivatives of the localized compact
core are obtained from the actual product rule, not postulated. -/
theorem electronLocalization_compactCore_momentum_graph (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) :
    ∃ d : Spatial.Bosons.ElectronPhononSpace,
      d =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] (fun x =>
        electronLocalizationCoefficient L y x • fderiv ℝ f x (momentumAxis j) +
          electronLocalizationCoefficientDerivative L j y x • f x) ∧
      (electronLocalization L y (compactFunctionL2 f hf.continuous hs), (-Complex.I) • d) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  let g := electronLocalizationCoreValue L y f
  have hg : ContDiff ℝ 1 g := electronLocalizationCoreValue_contDiff L y hf
  have hgs : HasCompactSupport g := electronLocalizationCoreValue_hasCompactSupport L y hs
  have hd := smoothTestAxisDerivative_continuous g j hg
  have hpartial := smoothTest_hasStrongPartial g j hg
  let d := compactFunctionL2 (smoothTestAxisDerivative g j) hd (strongPartial_hasCompactSupport hgs hpartial)
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [compactFunctionL2_ae (smoothTestAxisDerivative g j) hd
      (strongPartial_hasCompactSupport hgs hpartial)] with x hx
    exact hx.trans (electronLocalizationCoreValue_fderiv L y hf j x)
  · rw [electronLocalization_compactCore_eq L y hf hs]
    exact Spatial.Bosons.weylDerivative_compact_momentum_graph hg.continuous hgs hpartial hd

end Spatial.Analysis
