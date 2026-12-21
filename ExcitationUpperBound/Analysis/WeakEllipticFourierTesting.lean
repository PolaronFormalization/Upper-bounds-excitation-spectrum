import ExcitationUpperBound.Analysis.Sobolev.SobolevEllipticFourier
import ExcitationUpperBound.Analysis.InverseCompactFourierSobolev

/-! Transforming the actual weak elliptic equation against compact frequency tests. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The compact-frequency distribution identity follows from the weak PDE;
no Fourier resolvent equation is assumed. -/
theorem weakLaplacianEquation_fourier_tests (μ : ℝ) (u f : Spatial.OnePhonon)
    (hw : WeakLaplacianEquation μ u f) (φ : CompactSchwartzTest) :
    (∫ k, star (physicalFourierUnitary u k) *
      (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k)) =
        ∫ k, star (physicalFourierUnitary f k) * φ.val k := by
  obtain ⟨g, hg⟩ := exists_sobolevWeakSpace_inverse_compactFourier 2 φ
  have hz : physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2)) =ᵐ[volume] φ.val := by
    rw [hg, LinearIsometryEquiv.apply_symm_apply]
    exact CompactSchwartzTest.toLp_ae 2 φ
  have hL : physicalFourierUnitary (sobolevEllipticTestOperator μ g) =ᵐ[volume]
      fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k := by
    filter_upwards [sobolevEllipticTestOperator_fourier_ae μ g, hz] with k hL hz
    rw [hL, hz]
  have he : ⟪physicalFourierUnitary u, physicalFourierUnitary (sobolevEllipticTestOperator μ g)⟫_ℂ =
      ⟪physicalFourierUnitary f, physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2))⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    exact (weakLaplacianEquation_iff_sobolevTests μ u f).mp hw g
  rw [L2.inner_def, L2.inner_def] at he
  have hl : (∫ k, ⟪physicalFourierUnitary u k,
      physicalFourierUnitary (sobolevEllipticTestOperator μ g) k⟫_ℂ) =
      ∫ k, star (physicalFourierUnitary u k) * (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) := by
    apply integral_congr_ae
    filter_upwards [hL] with k hk
    simp only [hk, RCLike.inner_apply', starRingEnd_apply]
  have hr : (∫ k, ⟪physicalFourierUnitary f k,
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero 2)) k⟫_ℂ) =
      ∫ k, star (physicalFourierUnitary f k) * φ.val k := by
    apply integral_congr_ae
    filter_upwards [hz] with k hk
    simp only [hk, RCLike.inner_apply', starRingEnd_apply]
  rw [hl, hr] at he
  exact he

end Spatial.Analysis
