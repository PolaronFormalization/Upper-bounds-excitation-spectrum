import ExcitationUpperBound.Analysis.WeakEllipticRegularity

/-! The converse Fourier test argument and uniqueness for the existing weak
elliptic equation. The real symbol is transferred across the complex inner
product with the project's convention, linear in the second argument. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem weakLaplacianEquation_of_fourier_ae (μ : ℝ) (u f : Spatial.OnePhonon)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * physicalFourierUnitary u k)
      =ᵐ[volume] physicalFourierUnitary f) :
    WeakLaplacianEquation μ u f := by
  intro φ
  have hL := sobolevEllipticTestOperator_fourier_ae μ (compactTestToSobolev 2 φ)
  rw [compactTestToSobolev_zeroth] at hL
  rw [← physicalFourierUnitary.inner_map_map u
    (sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ)),
    ← physicalFourierUnitary.inner_map_map f (CompactSchwartzTest.toLp 2 φ),
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heq, hL] with k hk hL
  rw [hL]
  simp only [RCLike.inner_apply', starRingEnd_apply]
  have hs : star (((‖k‖ ^ 2 + μ : ℝ) : ℂ)) = (((‖k‖ ^ 2 + μ : ℝ) : ℂ)) :=
    RCLike.conj_ofReal _
  rw [← hk, star_mul, hs]
  ring

theorem weakLaplacianEquation_iff_fourier_ae (μ : ℝ) (u f : Spatial.OnePhonon) :
    WeakLaplacianEquation μ u f ↔
      (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * physicalFourierUnitary u k)
        =ᵐ[volume] physicalFourierUnitary f :=
  ⟨weakLaplacianEquation_fourier_ae μ u f, weakLaplacianEquation_of_fourier_ae μ u f⟩

theorem weakLaplacianEquation_unique {μ : ℝ} (hμ : 0 < μ)
    {u v f : Spatial.OnePhonon} (hu : WeakLaplacianEquation μ u f)
    (hv : WeakLaplacianEquation μ v f) : u = v := by
  apply physicalFourierUnitary.injective
  apply Lp.ext
  exact (weakLaplacianEquation_fourier_resolvent μ hμ u f hu).trans
    (EventuallyEq.symm (weakLaplacianEquation_fourier_resolvent μ hμ v f hv))

end Spatial.Analysis
