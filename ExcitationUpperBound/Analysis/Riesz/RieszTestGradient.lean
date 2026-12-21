import ExcitationUpperBound.Analysis.Riesz.RieszTestConvolutionLimit
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction
import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding
import ExcitationUpperBound.Analysis.WeakCoordinateFourier

/-! The actual Riesz image of a compact test is in H¹, its gradient energy is
exactly the test's L² energy, and the sharp Sobolev estimate gives its L⁶ bound.
There is no assertion that I₁ maps every L² input into L². -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal InnerProductSpace
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Fourier representative of the jth derivative, on the actual compact test class. -/
def rieszTestGradientFourier (j : Fin 3) (φ : CompactSchwartzTest)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  Complex.I * (k j : ℂ) * ((‖k‖⁻¹ : ℝ) •
    physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k)

private lemma measurable_rieszTestGradientFourier (j : Fin 3) (φ : CompactSchwartzTest) :
    AEStronglyMeasurable (rieszTestGradientFourier j φ) volume := by
  have hc : Measurable (fun k : Spatial.EuclideanSpace3 => Complex.I * (k j : ℂ)) := by
    simpa only [Pi.mul_def, Function.comp_def] using
      (measurable_const (a := Complex.I)).mul
        (Complex.measurable_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable)
  have hr : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖⁻¹ : ℝ)) := measurable_norm.fun_inv
  have hm := hc.aestronglyMeasurable.mul (hr.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ))))
  change AEStronglyMeasurable (fun k : Spatial.EuclideanSpace3 =>
    Complex.I * (k j : ℂ) * ((‖k‖⁻¹ : ℝ) • physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k)) volume
  simpa only [Pi.mul_def, Pi.smul_def'] using hm

lemma norm_rieszTestGradientFourier_le (j : Fin 3) (φ : CompactSchwartzTest)
    {k : Spatial.EuclideanSpace3} (hk : k ≠ 0) :
    ‖rieszTestGradientFourier j φ k‖ ≤
      ‖physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k‖ := by
  have hc : |k j| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j
  have hb : |k j| * ‖k‖⁻¹ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (norm_nonneg k))).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk))
  change ‖Complex.I * (k j : ℂ) * ((‖k‖⁻¹ : ℝ) •
    physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)

lemma memLp_rieszTestGradientFourier (j : Fin 3) (φ : CompactSchwartzTest) :
    MemLp (rieszTestGradientFourier j φ) 2 volume := by
  apply (Lp.memLp (physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ))).of_le
    (measurable_rieszTestGradientFourier j φ)
  have hn : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with k hk
  exact norm_rieszTestGradientFourier_le j φ hk

/-- Actual L² derivative classes, using the existing inverse physical unitary. -/
def rieszTestDerivative (j : Fin 3) (φ : CompactSchwartzTest) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm ((memLp_rieszTestGradientFourier j φ).toLp (rieszTestGradientFourier j φ))

lemma physicalFourier_rieszTestDerivative_ae (j : Fin 3) (φ : CompactSchwartzTest) :
    physicalFourierUnitary (rieszTestDerivative j φ) =ᵐ[volume] rieszTestGradientFourier j φ := by
  unfold rieszTestDerivative
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_rieszTestGradientFourier j φ).coeFn_toLp

private lemma physicalFourier_rieszTestConvolutionLp_test_ae (φ : CompactSchwartzTest) :
    physicalFourierUnitary (rieszTestConvolutionLp φ) =ᵐ[volume]
      (fun k => (‖k‖⁻¹ : ℝ) • physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k) := by
  have hu : physicalFourierUnitary (rieszTestConvolutionLp φ) =ᵐ[volume]
      rieszInverseRadiusFourierTest φ := by
    unfold rieszTestConvolutionLp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (memLp_inverse_radius_physicalFourier_test φ).coeFn_toLp
  filter_upwards [hu, physicalFourier_schwartz_ae φ.val] with k hu hφ
  rw [hu]
  exact congrArg (fun z : ℂ => (‖k‖⁻¹ : ℝ) • z) hφ.symm

lemma rieszTestDerivative_weak_identity (j : Fin 3) (φ : CompactSchwartzTest) :
    ∀ ψ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 ψ, rieszTestDerivative j φ⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j ψ),
          rieszTestConvolutionLp φ⟫_ℂ := by
  apply (weak_coordinate_identity_iff_fourier j _ _).mpr
  filter_upwards [physicalFourier_rieszTestConvolutionLp_test_ae φ,
    physicalFourier_rieszTestDerivative_ae j φ] with k hu hd
  rw [hu, hd]
  simp only [rieszTestGradientFourier, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, mul_assoc]

/-- Membership of the actual test convolution in the existing closed H¹ graph. -/
def rieszTestSobolev (φ : CompactSchwartzTest) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives (rieszTestConvolutionLp φ) (rieszTestDerivative · φ)
    (fun j => rieszTestDerivative_weak_identity j φ)

lemma rieszTestSobolev_zero (φ : CompactSchwartzTest) :
    (rieszTestSobolev φ).val (SobolevMultiIndex.zero 1) = rieszTestConvolutionLp φ :=
  sobolevOrderOneCoordinates_zero _ _

lemma rieszTestSobolev_first (φ : CompactSchwartzTest) (j : Fin 3) :
    (rieszTestSobolev φ).val (sobolevFirstIndex j) = rieszTestDerivative j φ :=
  sobolevOrderOneCoordinates_first _ _ _

private lemma rieszTestGradientFourier_norm_sum (φ : CompactSchwartzTest)
    {k : Spatial.EuclideanSpace3} (hk : k ≠ 0) :
    (∑ j : Fin 3, ‖rieszTestGradientFourier j φ k‖ ^ 2) =
      ‖physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k‖ ^ 2 := by
  have he (j : Fin 3) : ‖rieszTestGradientFourier j φ k‖ ^ 2 =
      (k j) ^ 2 * ((‖k‖⁻¹) ^ 2 *
        ‖physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k‖ ^ 2) := by
    simp only [rieszTestGradientFourier, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_smul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), mul_pow, sq_abs]
  simp_rw [he]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
  field_simp [norm_ne_zero_iff.mpr hk]

/-- Exact gradient energy: the three multipliers k_j/|k| have squared sum one a.e. -/
theorem rieszTestSobolev_gradient_energy (φ : CompactSchwartzTest) :
    (∑ j : Fin 3, ‖(rieszTestSobolev φ).val (sobolevFirstIndex j)‖ ^ 2) =
      ‖CompactSchwartzTest.toLp 2 φ‖ ^ 2 := by
  have hi (j : Fin 3) : Integrable (fun k => ‖rieszTestGradientFourier j φ k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (measurable_rieszTestGradientFourier j φ)).mp
      (memLp_rieszTestGradientFourier j φ)
  have hn (j : Fin 3) : ‖rieszTestDerivative j φ‖ ^ 2 =
      ∫ k, ‖rieszTestGradientFourier j φ k‖ ^ 2 := by
    rw [← (physicalFourierUnitary (H := ℂ)).norm_map (rieszTestDerivative j φ), l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    exact (physicalFourier_rieszTestDerivative_ae j φ).mono (fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)
  simp_rw [rieszTestSobolev_first, hn]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j)]
  calc
    _ = ∫ k, ‖physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k‖ ^ 2 := by
      apply integral_congr_ae
      have hn : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with k hk
      exact rieszTestGradientFourier_norm_sum φ hk
    _ = ‖physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ)‖ ^ 2 := (l2_norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by rw [physicalFourierUnitary.norm_map]

lemma rieszTestSobolev_gradient_norm (φ : CompactSchwartzTest) :
    sobolevGradientNorm (rieszTestSobolev φ) = ‖CompactSchwartzTest.toLp 2 φ‖ := by
  unfold sobolevGradientNorm
  rw [rieszTestSobolev_gradient_energy, Real.sqrt_sq (norm_nonneg _)]

/-- The actual L⁶ Riesz test class, obtained by the already proved H¹ Sobolev inequality. -/
def rieszTestLpSix (φ : CompactSchwartzTest) :
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) := sobolevToLpSix (rieszTestSobolev φ)

lemma rieszTestLpSix_ae (φ : CompactSchwartzTest) :
    rieszTestLpSix φ =ᵐ[volume] rieszTestConvolution φ := by
  have he := sobolevToLpSix_ae (rieszTestSobolev φ)
  rw [rieszTestSobolev_zero] at he
  exact he.trans (rieszTestConvolutionLp_ae φ)

/-- The source sharp test bound needed to extend I₁:L²→L⁶ by density. -/
theorem norm_rieszTestLpSix_le (φ : CompactSchwartzTest) :
    ‖rieszTestLpSix φ‖ ≤ (4 / Real.sqrt 3) * ‖CompactSchwartzTest.toLp 2 φ‖ := by
  exact (sobolevToLpSix_norm_le (rieszTestSobolev φ)).trans_eq
    (congrArg (fun r : ℝ => (4 / Real.sqrt 3) * r) (rieszTestSobolev_gradient_norm φ))

end Spatial.Analysis
