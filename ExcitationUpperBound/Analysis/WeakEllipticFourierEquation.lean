import ExcitationUpperBound.Analysis.WeakEllipticFourierTesting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The actual weak elliptic PDE implies its almost-everywhere Fourier equation.
Compact frequency tests separate the locally integrable residual. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

def ellipticFourierResidual (μ : ℝ) (u f : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  star (physicalFourierUnitary u k) * ((‖k‖ ^ 2 + μ : ℝ) : ℂ) -
    star (physicalFourierUnitary f k)

lemma locallyIntegrable_ellipticFourierResidual (μ : ℝ) (u f : Spatial.OnePhonon) :
    LocallyIntegrable (ellipticFourierResidual μ u f) volume := by
  have hU : LocallyIntegrable (fun k => star (physicalFourierUnitary u k)) volume :=
    (Lp.memLp (physicalFourierUnitary u)).star.locallyIntegrable (by norm_num)
  have hV : LocallyIntegrable (fun k => star (physicalFourierUnitary f k)) volume :=
    (Lp.memLp (physicalFourierUnitary f)).star.locallyIntegrable (by norm_num)
  have hc : Continuous (fun k : Spatial.EuclideanSpace3 => ((‖k‖ ^ 2 + μ : ℝ) : ℂ)) := by fun_prop
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact ((hU.integrableOn_isCompact hK).mul_continuousOn hc.continuousOn hK).sub
    (hV.integrableOn_isCompact hK)

lemma integrable_fourier_elliptic_test (μ : ℝ) (u : Spatial.OnePhonon)
    (φ : CompactSchwartzTest) :
    Integrable (fun k => star (physicalFourierUnitary u k) *
      (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k)) volume := by
  have hU : LocallyIntegrable (fun k => star (physicalFourierUnitary u k)) volume :=
    (Lp.memLp (physicalFourierUnitary u)).star.locallyIntegrable (by norm_num)
  have hc : Continuous (fun k : Spatial.EuclideanSpace3 =>
      ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) := by fun_prop
  have hs : HasCompactSupport (fun k : Spatial.EuclideanSpace3 =>
      ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) := φ.property.mul_left
  simpa only [smul_eq_mul] using hU.integrable_smul_right_of_hasCompactSupport hc hs

lemma integrable_fourier_compact_test (u : Spatial.OnePhonon) (φ : CompactSchwartzTest) :
    Integrable (fun k => star (physicalFourierUnitary u k) * φ.val k) volume := by
  have hU : LocallyIntegrable (fun k => star (physicalFourierUnitary u k)) volume :=
    (Lp.memLp (physicalFourierUnitary u)).star.locallyIntegrable (by norm_num)
  simpa only [smul_eq_mul] using
    hU.integrable_smul_right_of_hasCompactSupport φ.val.continuous φ.property

/-- The Fourier equation is derived from the actual compact-test weak PDE. -/
theorem weakLaplacianEquation_fourier_ae (μ : ℝ) (u f : Spatial.OnePhonon)
    (hw : WeakLaplacianEquation μ u f) :
    (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * physicalFourierUnitary u k) =ᵐ[volume]
      physicalFourierUnitary f := by
  have hz : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ellipticFourierResidual μ u f k = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrable_ellipticFourierResidual μ u f)
    intro q hq hqs
    let φ : CompactSchwartzTest := CompactSchwartzTest.ofFunction
      (Complex.ofRealCLM ∘ q) (Complex.ofRealCLM.contDiff.comp hq)
        (hqs.comp_left (g := Complex.ofRealCLM) rfl)
    have he := weakLaplacianEquation_fourier_tests μ u f hw φ
    calc
      (∫ k, q k • ellipticFourierResidual μ u f k) =
          ∫ k, star (physicalFourierUnitary u k) *
            (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) -
              star (physicalFourierUnitary f k) * φ.val k := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun k => by
          change (q k : ℂ) * (star (physicalFourierUnitary u k) *
            ((‖k‖ ^ 2 + μ : ℝ) : ℂ) - star (physicalFourierUnitary f k)) =
              star (physicalFourierUnitary u k) *
                (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (q k : ℂ)) -
                  star (physicalFourierUnitary f k) * (q k : ℂ)
          ring)
      _ = (∫ k, star (physicalFourierUnitary u k) *
            (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k)) -
          ∫ k, star (physicalFourierUnitary f k) * φ.val k :=
        integral_sub (integrable_fourier_elliptic_test μ u φ) (integrable_fourier_compact_test f φ)
      _ = 0 := sub_eq_zero.mpr he
  filter_upwards [hz] with k hk
  change star (physicalFourierUnitary u k) * ((‖k‖ ^ 2 + μ : ℝ) : ℂ) -
    star (physicalFourierUnitary f k) = 0 at hk
  have hs := congrArg (fun z : ℂ => star z) (sub_eq_zero.mp hk)
  have hB : star (((‖k‖ ^ 2 + μ : ℝ) : ℂ)) = ((‖k‖ ^ 2 + μ : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul, star_star, hB] at hs
  simpa only [mul_comm] using hs

end Spatial.Analysis
