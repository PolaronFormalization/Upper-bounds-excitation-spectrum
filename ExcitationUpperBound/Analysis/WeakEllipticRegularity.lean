import ExcitationUpperBound.Analysis.WeakEllipticFourierEquation
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierResolventGain

/-! Elliptic gain from the actual weak PDE, with no Fourier equation assumed. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- Positivity of mu permits division in the derived Fourier equation. -/
theorem weakLaplacianEquation_fourier_resolvent (μ : ℝ) (hμ : 0 < μ)
    (u f : Spatial.OnePhonon) (hw : WeakLaplacianEquation μ u f) :
    physicalFourierUnitary u =ᵐ[volume]
      fun k => physicalFourierUnitary f k / ((‖k‖ ^ 2 + μ : ℝ) : ℂ) := by
  filter_upwards [weakLaplacianEquation_fourier_ae μ u f hw] with k hk
  have hd : ((‖k‖ ^ 2 + μ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖k‖) hμ))
  apply (eq_div_iff hd).mpr
  exact (mul_comm _ _).trans hk

/-- The source H^(m+2) estimate, constructed from compact-test weak derivatives. -/
theorem exists_sobolevWeakSpace_of_weakLaplacianEquation {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : Spatial.OnePhonon) (f : SobolevWeakSpace m)
    (hw : WeakLaplacianEquation μ u (f.val (SobolevMultiIndex.zero m))) :
    ∃ g : SobolevWeakSpace (m + 2),
      g.val (SobolevMultiIndex.zero (m + 2)) = u ∧
      ‖g‖ ≤ sobolevResolventGainConstant m μ * ‖f‖ :=
  exists_sobolevWeakSpace_of_fourier_resolvent μ hμ u f
    (weakLaplacianEquation_fourier_ae μ u (f.val (SobolevMultiIndex.zero m)) hw)

end Spatial.Analysis
