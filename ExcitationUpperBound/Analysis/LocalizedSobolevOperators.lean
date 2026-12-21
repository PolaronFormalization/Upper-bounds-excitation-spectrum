import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoffOperator
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations
import ExcitationUpperBound.Trial.Electron.ElectronFieldSandwich

/-! Spatially localized electron translations. The actual overlap multiplier
vanishes whenever the two cutoff supports are disjoint. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

/-- The literal scalar-electron operator `u_R τ_y u_R`, where
`τ_y f(x) = f(x-y)`. -/
def localizedElectronTranslation (R : ℝ) (hR : 0 < R) (y : Spatial.EuclideanSpace3) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).comp
    ((lpTranslation 2 y).toContinuousLinearMap.comp
      (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR))

theorem localizedElectronTranslation_apply (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    localizedElectronTranslation R hR y u =
      cutoffLp 2 R (lpTranslation 2 y (cutoffLp 2 R u)) := by
  simp only [localizedElectronTranslation, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, spatialCutoffDerivativeMultiplier_zero]

theorem localizedElectronTranslation_ae (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    localizedElectronTranslation R hR y u =ᵐ[volume]
      fun x => (spatialCutoff R x : ℂ) * (spatialCutoff R (x-y) : ℂ) * u (x-y) := by
  rw [localizedElectronTranslation_apply]
  have hp := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae (cutoffLp_ae 2 R u)
  filter_upwards [cutoffLp_ae 2 R (lpTranslation 2 y (cutoffLp 2 R u)),
    lpTranslation_ae 2 y (cutoffLp 2 R u), hp] with x hcut htrans hp
  simp only [cutoffRepresentative] at hcut hp
  rw [hcut, htrans, hp]
  ring

theorem localizedElectronTranslation_norm (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) : ‖localizedElectronTranslation R hR y‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [localizedElectronTranslation_apply, one_mul]
  exact (norm_cutoffLp_le 2 R _).trans
    (by rw [LinearIsometry.norm_map]; exact norm_cutoffLp_le 2 R u)

theorem spatialCutoff_overlap_zero (R : ℝ) (hR : 0 < R)
    (y x : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) :
    spatialCutoff R x * spatialCutoff R (x-y) = 0 := by
  by_cases hx : 2*R ≤ ‖x‖
  · rw [spatialCutoff_eq_zero hR hx, zero_mul]
  · have htri : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
      calc
        ‖y‖ = ‖x-(x-y)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hxy : 2*R ≤ ‖x-y‖ := by linarith
    rw [spatialCutoff_eq_zero hR hxy, mul_zero]

theorem localizedElectronTranslation_eq_zero (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) :
    localizedElectronTranslation R hR y = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [localizedElectronTranslation_ae R hR y u, Lp.coeFn_zero ℂ 2 volume]
    with x hx hz
  change (localizedElectronTranslation R hR y u) x = (0 : Spatial.OnePhonon) x
  rw [hx, hz, ← Complex.ofReal_mul, spatialCutoff_overlap_zero R hR y x hy]
  simp

/-- The same overlap, lifted by the proved Sobolev Leibniz rule. -/
def localizedSobolevTranslation (m : ℕ) (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) : SobolevWeakSpace m →L[ℂ] SobolevWeakSpace m :=
  (sobolevCutoffOperator m R hR).comp
    ((sobolevTranslation m y).toContinuousLinearMap.comp (sobolevCutoffOperator m R hR))

theorem localizedSobolevTranslation_zeroth (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (g : SobolevWeakSpace 1) :
    (localizedSobolevTranslation 1 R hR y g).val (SobolevMultiIndex.zero 1) =
      localizedElectronTranslation R hR y (g.val (SobolevMultiIndex.zero 1)) := by
  simp only [localizedSobolevTranslation, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, sobolevCutoffOperator_apply,
    sobolevCutoff_zeroth, sobolevTranslation_zeroth, localizedElectronTranslation_apply]

theorem localizedSobolevTranslation_uniform_norm (m : ℕ) (R : ℝ) (hR : 0 < R)
    (hlarge : 1 ≤ R) (y : Spatial.EuclideanSpace3) :
    ‖localizedSobolevTranslation m R hR y‖ ≤ (sobolevCutoffUniformConstant m)^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro g
  have hcut (u : SobolevWeakSpace m) : ‖sobolevCutoffOperator m R hR u‖ ≤
      sobolevCutoffUniformConstant m * ‖u‖ :=
    ((sobolevCutoffOperator m R hR).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (sobolevCutoffOperator_uniform_norm m R hR hlarge)
        (norm_nonneg u))
  change ‖sobolevCutoffOperator m R hR
    (sobolevTranslation m y (sobolevCutoffOperator m R hR g))‖ ≤ _
  have ht := hcut (sobolevTranslation m y (sobolevCutoffOperator m R hR g))
  rw [LinearIsometry.norm_map] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (hcut g)
    (sobolevCutoffUniformConstant_nonneg m)).trans (le_of_eq (by ring)))

theorem localizedSobolevTranslation_eq_zero (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) :
    localizedSobolevTranslation 1 R hR y = 0 := by
  apply ContinuousLinearMap.ext
  intro g
  apply sobolevWeakSpace_zeroth_injective 1
  change (localizedSobolevTranslation 1 R hR y g).val (SobolevMultiIndex.zero 1) = 0
  rw [localizedSobolevTranslation_zeroth, localizedElectronTranslation_eq_zero R hR y hy,
    ContinuousLinearMap.zero_apply]

/-- An actual smoothing operator followed by the compact electron overlap. -/
def localizedSobolevOperator (R : ℝ) (hR : 0 < R) (y : Spatial.EuclideanSpace3)
    (S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  (localizedSobolevTranslation 1 R hR y).comp S

theorem localizedSobolevOperator_value (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    electronSobolevValueOperator (localizedSobolevOperator R hR y S) =
      (localizedElectronTranslation R hR y).comp (electronSobolevValueOperator S) := by
  apply ContinuousLinearMap.ext
  intro u
  exact localizedSobolevTranslation_zeroth R hR y (S u)

theorem localizedSobolevOperator_uniform_norm (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    ‖localizedSobolevOperator R hR y S‖ ≤ (sobolevCutoffUniformConstant 1)^2 * ‖S‖ :=
  ((localizedSobolevTranslation 1 R hR y).opNorm_comp_le S).trans
    (mul_le_mul_of_nonneg_right (localizedSobolevTranslation_uniform_norm 1 R hR hlarge y)
      (norm_nonneg S))

theorem localizedSobolevOperator_eq_zero (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖)
    (S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    localizedSobolevOperator R hR y S = 0 := by
  unfold localizedSobolevOperator
  rw [localizedSobolevTranslation_eq_zero R hR y hy, ContinuousLinearMap.zero_comp]

end Spatial.Analysis
