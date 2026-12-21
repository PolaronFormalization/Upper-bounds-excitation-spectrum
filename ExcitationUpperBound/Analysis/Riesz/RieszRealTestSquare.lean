import ExcitationUpperBound.Analysis.Riesz.RieszCoulombSquare
import ExcitationUpperBound.Analysis.ScaledCompactTests

/-! Signed real test densities in the Coulomb square identity. A genuine smooth
nonnegative test majorant supplies absolute integrability; the parallelogram
identity polarizes the already verified nonnegative square formula. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem exists_nonnegative_compactTest_majorant (φ : CompactSchwartzTest) :
    ∃ Φ : CompactSchwartzTest, (∀ x, 0 ≤ (Φ.val x).re) ∧
      (∀ x, (Φ.val x).im = 0) ∧ ∀ x, ‖φ.val x‖ ≤ (Φ.val x).re := by
  obtain ⟨M, hM⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  have hMpos : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR, hs⟩ := φ.property.isBounded.subset_ball_lt 0 (0 : Spatial.EuclideanSpace3)
  let Φ := CompactSchwartzTest.smul (M : ℂ) (compactScaledCutoff R hR)
  have he (x : Spatial.EuclideanSpace3) : Φ.val x = (M * spatialCutoff R x : ℝ) := by
    simp only [Φ, CompactSchwartzTest.smul_apply, compactScaledCutoff_apply, Complex.ofReal_mul]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x
    rw [he, Complex.ofReal_re]
    exact mul_nonneg hMpos (spatialCutoff_nonneg R x)
  · intro x
    rw [he, Complex.ofReal_im]
  · intro x
    rw [he, Complex.ofReal_re]
    by_cases hx : φ.val x = 0
    · rw [hx, norm_zero]
      exact mul_nonneg hMpos (spatialCutoff_nonneg R x)
    · have hm : x ∈ tsupport (φ.val : Spatial.EuclideanSpace3 → ℂ) :=
        subset_closure (Function.mem_support.mpr hx)
      have hxR : ‖x‖ ≤ R := by
        exact (show ‖x‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using hs hm).le
      rw [spatialCutoff_eq_one hR hxR, mul_one]
      exact hM x

lemma rieszTestConvolutionLp_add (φ ψ : CompactSchwartzTest) :
    rieszTestConvolutionLp (CompactSchwartzTest.add φ ψ) =
      rieszTestConvolutionLp φ + rieszTestConvolutionLp ψ := by
  have he (x : Spatial.EuclideanSpace3) :
      rieszTestConvolution (CompactSchwartzTest.add φ ψ) x =
        rieszTestConvolution φ x + rieszTestConvolution ψ x := by
    simp only [rieszTestConvolution_apply, CompactSchwartzTest.add_apply, smul_add]
    exact integral_add (integrable_rieszTestConvolution_integrand φ x)
      (integrable_rieszTestConvolution_integrand ψ x)
  apply Lp.ext
  filter_upwards [rieszTestConvolutionLp_ae (CompactSchwartzTest.add φ ψ),
    rieszTestConvolutionLp_ae φ, rieszTestConvolutionLp_ae ψ,
    Lp.coeFn_add (rieszTestConvolutionLp φ) (rieszTestConvolutionLp ψ)] with x ha hφ hψ hs
  simp only [Pi.add_apply] at hs
  rw [ha, hs, hφ, hψ, he]

lemma rieszTestConvolutionLp_smul (c : ℂ) (φ : CompactSchwartzTest) :
    rieszTestConvolutionLp (CompactSchwartzTest.smul c φ) = c • rieszTestConvolutionLp φ := by
  have he (x : Spatial.EuclideanSpace3) :
      rieszTestConvolution (CompactSchwartzTest.smul c φ) x = c * rieszTestConvolution φ x := by
    simp only [rieszTestConvolution_apply, CompactSchwartzTest.smul_apply]
    calc
      _ = ∫ a, c * (rieszKernelOne a • φ.val (x - a)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun a => by simp only [Complex.real_smul]; ring)
      _ = _ := integral_const_mul c _
  apply Lp.ext
  filter_upwards [rieszTestConvolutionLp_ae (CompactSchwartzTest.smul c φ),
    rieszTestConvolutionLp_ae φ, Lp.coeFn_smul c (rieszTestConvolutionLp φ)] with x hc hφ hs
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hc, hs, hφ, he]

/-- Signed real tests satisfy the actual finite ordinary Coulomb square formula. -/
theorem rieszRealTest_square_pairing (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) :
    Integrable (fun q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2)) volume ∧
    ‖rieszTestConvolutionLp φ‖ ^ 2 =
      ∫ q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2) := by
  obtain ⟨Φ, hΦpos, hΦreal, hΦbound⟩ := exists_nonnegative_compactTest_majorant φ
  let U := CompactSchwartzTest.add Φ φ
  let V := CompactSchwartzTest.add Φ (CompactSchwartzTest.smul (-1) φ)
  have hU (x : Spatial.EuclideanSpace3) : (U.val x).re = (Φ.val x).re + (φ.val x).re := by
    simp only [U, CompactSchwartzTest.add_apply, Complex.add_re]
  have hV (x : Spatial.EuclideanSpace3) : (V.val x).re = (Φ.val x).re - (φ.val x).re := by
    simp [V, CompactSchwartzTest.add_apply, CompactSchwartzTest.smul_apply, sub_eq_add_neg]
  have hUp : ∀ x, 0 ≤ (U.val x).re := by
    intro x
    rw [hU]
    have hh := (Complex.abs_re_le_norm (φ.val x)).trans (hΦbound x)
    linarith [neg_abs_le (φ.val x).re]
  have hVp : ∀ x, 0 ≤ (V.val x).re := by
    intro x
    rw [hV]
    exact sub_nonneg.mpr ((le_abs_self _).trans
      ((Complex.abs_re_le_norm (φ.val x)).trans (hΦbound x)))
  have hUr : ∀ x, (U.val x).im = 0 := by
    intro x
    simp [U, CompactSchwartzTest.add_apply, hΦreal, hreal]
  have hVr : ∀ x, (V.val x).im = 0 := by
    intro x
    simp [V, CompactSchwartzTest.add_apply, CompactSchwartzTest.smul_apply, hΦreal, hreal]
  let Q := fun (t : CompactSchwartzTest) (q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) =>
    (t.val q.1).re * (t.val q.2).re * rieszKernelTwo (q.1 - q.2)
  have hiΦ : Integrable (Q Φ) volume := (rieszTestConvolution_square_pairing Φ hΦpos hΦreal).1
  have hiU : Integrable (Q U) volume := (rieszTestConvolution_square_pairing U hUp hUr).1
  have hiV : Integrable (Q V) volume := (rieszTestConvolution_square_pairing V hVp hVr).1
  have hmeas : Measurable (Q φ) := by
    have hr := (Complex.continuous_re.comp φ.val.continuous).measurable
    exact ((hr.comp measurable_fst).mul (hr.comp measurable_snd)).mul
      (measurable_rieszKernelTwo.comp (measurable_fst.sub measurable_snd))
  have hiφ : Integrable (Q φ) volume := by
    apply hiΦ.mono' hmeas.aestronglyMeasurable
    apply Eventually.of_forall
    intro q
    change ‖(φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rieszKernelTwo_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((Complex.abs_re_le_norm (φ.val q.1)).trans (hΦbound q.1))
      ((Complex.abs_re_le_norm (φ.val q.2)).trans (hΦbound q.2))
      (abs_nonneg _) (hΦpos _)) (rieszKernelTwo_nonneg _)
  refine ⟨hiφ, ?_⟩
  have he : (∫ q, Q U q + Q V q) = ∫ q, 2 * (Q Φ q + Q φ q) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    dsimp only [Q]
    rw [hU, hU, hV, hV]
    ring
  rw [integral_add hiU hiV, integral_const_mul,
    integral_add hiΦ hiφ] at he
  rw [← norm_rieszTestConvolutionLp_sq U hUp hUr,
    ← norm_rieszTestConvolutionLp_sq V hVp hVr,
    ← norm_rieszTestConvolutionLp_sq Φ hΦpos hΦreal] at he
  simp only [U, V, rieszTestConvolutionLp_add, rieszTestConvolutionLp_smul,
    neg_one_smul, ← sub_eq_add_neg] at he
  have hp := parallelogram_law_with_norm ℂ (rieszTestConvolutionLp Φ) (rieszTestConvolutionLp φ)
  nlinarith [hp]

end Spatial.Analysis
