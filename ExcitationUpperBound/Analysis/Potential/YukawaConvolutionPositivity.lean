import ExcitationUpperBound.Analysis.Potential.YukawaInverse
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity

/-! Strict positivity of the actual continuous Yukawa integral for a real,
nonnegative, nonzero L² density class. The singular kernel point is null. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma yukawaConvolution_ofReal (μ : ℝ) (ρ : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) :
    yukawaConvolution μ (fun y => (ρ y : ℂ)) x =
      ((∫ y, yukawaKernel μ (x - y) * ρ y : ℝ) : ℂ) := by
  unfold yukawaConvolution
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => (Complex.ofReal_mul _ _).symm)

lemma integrable_real_yukawaConvolution {μ : ℝ} (hμ : 0 < μ)
    {ρ : Spatial.EuclideanSpace3 → ℝ} (hρ : MemLp ρ 2 volume)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => yukawaKernel μ (x - y) * ρ y) volume := by
  have hi := Complex.reCLM.integrable_comp (integrable_yukawaConvolution hμ hρ.ofReal x)
  change Integrable (fun y : Spatial.EuclideanSpace3 =>
    (((yukawaKernel μ (x - y) : ℂ) * (ρ y : ℂ)).re)) volume at hi
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hi

lemma ae_pos_translated_yukawaKernel (μ : ℝ) (x : Spatial.EuclideanSpace3) :
    ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, 0 < yukawaKernel μ (x - y) := by
  have hn : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with y hy
  exact yukawaKernel_pos μ (sub_ne_zero.mpr (Ne.symm hy))

theorem yukawaConvolution_ofReal_re_pos {μ : ℝ} (hμ : 0 < μ)
    {ρ : Spatial.EuclideanSpace3 → ℝ} (hρ : MemLp ρ 2 volume)
    (hpos : ∀ᵐ y ∂volume, 0 ≤ ρ y) (hne : ¬ ρ =ᵐ[volume] 0)
    (x : Spatial.EuclideanSpace3) :
    0 < (yukawaConvolution μ (fun y => (ρ y : ℂ)) x).re := by
  rw [yukawaConvolution_ofReal, Complex.ofReal_re]
  exact integral_pos_of_ae_pos_mul (ae_pos_translated_yukawaKernel μ x) hpos hne
    (integrable_real_yukawaConvolution hμ hρ x)

lemma yukawaConvolution_ofReal_im (μ : ℝ) (ρ : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) :
    (yukawaConvolution μ (fun y => (ρ y : ℂ)) x).im = 0 := by
  rw [yukawaConvolution_ofReal, Complex.ofReal_im]

end Spatial.Analysis
