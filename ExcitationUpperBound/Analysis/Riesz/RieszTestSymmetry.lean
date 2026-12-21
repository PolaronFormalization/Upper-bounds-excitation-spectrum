import ExcitationUpperBound.Analysis.Riesz.RieszTestConvolutionLimit

/-! Conjugate-first symmetry of the actual Riesz test convolution. Plancherel
and the real inverse-radius multiplier prove the symmetry; genuine L² products
then identify the absolutely integrable ordinary spatial pairings. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma physicalFourier_rieszTestValue_ae (φ : CompactSchwartzTest) :
    physicalFourierUnitary (rieszTestConvolutionLp φ) =ᵐ[volume] rieszInverseRadiusFourierTest φ := by
  unfold rieszTestConvolutionLp
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_inverse_radius_physicalFourier_test φ).coeFn_toLp

/-- The actual test L² values have a symmetric conjugate-first Hilbert pairing. -/
theorem inner_rieszTestConvolution_symmetric (φ ψ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, rieszTestConvolutionLp ψ⟫_ℂ =
      ⟪rieszTestConvolutionLp φ, CompactSchwartzTest.toLp 2 ψ⟫_ℂ := by
  calc
    _ = ⟪physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ),
        physicalFourierUnitary (rieszTestConvolutionLp ψ)⟫_ℂ :=
      ((physicalFourierUnitary (H := ℂ)).inner_map_map
        (CompactSchwartzTest.toLp 2 φ) (rieszTestConvolutionLp ψ)).symm
    _ = ⟪physicalFourierUnitary (rieszTestConvolutionLp φ),
        physicalFourierUnitary (CompactSchwartzTest.toLp 2 ψ)⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physicalFourier_schwartz_ae φ.val, physicalFourier_schwartz_ae ψ.val,
        physicalFourier_rieszTestValue_ae φ, physicalFourier_rieszTestValue_ae ψ]
        with k hφ hψ hrφ hrψ
      have hφ' : physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) k =
          physicalFourierIntegral φ.val k := hφ
      have hψ' : physicalFourierUnitary (CompactSchwartzTest.toLp 2 ψ) k =
          physicalFourierIntegral ψ.val k := hψ
      rw [hφ', hψ', hrφ, hrψ]
      change ⟪physicalFourierIntegral φ.val k,
        (‖k‖⁻¹ : ℝ) • physicalFourierIntegral ψ.val k⟫_ℂ =
        ⟪(‖k‖⁻¹ : ℝ) • physicalFourierIntegral φ.val k, physicalFourierIntegral ψ.val k⟫_ℂ
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_real_right, inner_smul_real_left]
    _ = _ := (physicalFourierUnitary (H := ℂ)).inner_map_map
      (rieszTestConvolutionLp φ) (CompactSchwartzTest.toLp 2 ψ)

private lemma test_rieszPairing_left_ae (φ ψ : CompactSchwartzTest) :
    (fun x => ⟪(CompactSchwartzTest.toLp 2 φ) x, rieszTestConvolutionLp ψ x⟫_ℂ) =ᵐ[volume]
      (fun x => star (φ.val x) * rieszTestConvolution ψ x) := by
  filter_upwards [CompactSchwartzTest.toLp_ae 2 φ, rieszTestConvolutionLp_ae ψ] with x hφ hψ
  rw [hφ, hψ]
  simp only [RCLike.inner_apply', starRingEnd_apply]

private lemma test_rieszPairing_right_ae (φ ψ : CompactSchwartzTest) :
    (fun x => ⟪rieszTestConvolutionLp φ x, (CompactSchwartzTest.toLp 2 ψ) x⟫_ℂ) =ᵐ[volume]
      (fun x => star (rieszTestConvolution φ x) * ψ.val x) := by
  filter_upwards [rieszTestConvolutionLp_ae φ, CompactSchwartzTest.toLp_ae 2 ψ] with x hφ hψ
  rw [hφ, hψ]
  simp only [RCLike.inner_apply', starRingEnd_apply]

/-- Absolute integrability is obtained from the actual square-integrable spatial values. -/
lemma integrable_star_test_mul_rieszTestConvolution (φ ψ : CompactSchwartzTest) :
    Integrable (fun x => star (φ.val x) * rieszTestConvolution ψ x) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (CompactSchwartzTest.toLp 2 φ) (rieszTestConvolutionLp ψ)).congr
    (test_rieszPairing_left_ae φ ψ)

lemma integrable_star_rieszTestConvolution_mul_test (φ ψ : CompactSchwartzTest) :
    Integrable (fun x => star (rieszTestConvolution φ x) * ψ.val x) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (rieszTestConvolutionLp φ) (CompactSchwartzTest.toLp 2 ψ)).congr
    (test_rieszPairing_right_ae φ ψ)

lemma integral_star_test_mul_rieszTestConvolution (φ ψ : CompactSchwartzTest) :
    (∫ x, star (φ.val x) * rieszTestConvolution ψ x) =
      ⟪CompactSchwartzTest.toLp 2 φ, rieszTestConvolutionLp ψ⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (test_rieszPairing_left_ae φ ψ).symm

lemma integral_star_rieszTestConvolution_mul_test (φ ψ : CompactSchwartzTest) :
    (∫ x, star (rieszTestConvolution φ x) * ψ.val x) =
      ⟪rieszTestConvolutionLp φ, CompactSchwartzTest.toLp 2 ψ⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (test_rieszPairing_right_ae φ ψ).symm

/-- The actual ordinary convolution is conjugate-first symmetric on complex tests. -/
theorem rieszTestConvolution_pairing_symmetric (φ ψ : CompactSchwartzTest) :
    (∫ x, star (φ.val x) * rieszTestConvolution ψ x) =
      ∫ x, star (rieszTestConvolution φ x) * ψ.val x := by
  rw [integral_star_test_mul_rieszTestConvolution, integral_star_rieszTestConvolution_mul_test]
  exact inner_rieszTestConvolution_symmetric φ ψ

end Spatial.Analysis
