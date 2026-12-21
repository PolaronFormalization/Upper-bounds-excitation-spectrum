import ExcitationUpperBound.Pekar.Field.FieldSquareReference
noncomputable section
namespace Spatial.Analysis

def pekarFieldFourthMoment : ℝ := ∫ y : Spatial.EuclideanSpace3, (pekarFieldConvolutionRepresentative y)^4

def pekarCenteringPolynomial (lam γ : ℝ) (z : Spatial.EuclideanSpace3) (t : ℝ) : ℝ :=
  ‖z‖^2+lam*(t-pekarFieldFourthMoment)^2*((t-pekarFieldFourthMoment)^2-γ^2)

theorem pekarCenteringPolynomial_continuous (lam γ : ℝ) :
    Continuous (fun p : Spatial.EuclideanSpace3 × ℝ => pekarCenteringPolynomial lam γ p.1 p.2) := by
  unfold pekarCenteringPolynomial
  fun_prop

theorem pekarCenteringPolynomial_local_upper (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (z : Spatial.EuclideanSpace3) (t : ℝ) (hgap : |t-pekarFieldFourthMoment| ≤ γ) :
    pekarCenteringPolynomial lam γ z t ≤ ‖z‖^2 := by
  have hs : (t-pekarFieldFourthMoment)^2 ≤ γ^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (t-pekarFieldFourthMoment)) hγ).mpr hgap
  have ht := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hlam (sq_nonneg (t-pekarFieldFourthMoment))) (sub_nonpos.mpr hs)
  unfold pekarCenteringPolynomial
  linarith only [ht]

theorem pekarCenteringPolynomial_global_upper (lam γ Z D : ℝ) (hlam : 0 ≤ lam) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (z : Spatial.EuclideanSpace3) (t : ℝ) (hz : ‖z‖ ≤ Z) (ht : |t-pekarFieldFourthMoment| ≤ D) :
    max (pekarCenteringPolynomial lam γ z t) 0 ≤ Z^2+lam*D^4 := by
  have hsz : ‖z‖^2 ≤ Z^2 := (sq_le_sq₀ (norm_nonneg z) hZ).mpr hz
  have hs : (t-pekarFieldFourthMoment)^2 ≤ D^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (t-pekarFieldFourthMoment)) hD).mpr ht
  have hs4 : (t-pekarFieldFourthMoment)^4 ≤ D^4 := by
    have h := (sq_le_sq₀ (sq_nonneg (t-pekarFieldFourthMoment)) (sq_nonneg D)).mpr hs
    nlinarith only [h]
  have hterm : lam*(t-pekarFieldFourthMoment)^2*((t-pekarFieldFourthMoment)^2-γ^2) ≤
      lam*(t-pekarFieldFourthMoment)^4 := by
    have hnon := mul_nonneg (mul_nonneg hlam (sq_nonneg (t-pekarFieldFourthMoment))) (sq_nonneg γ)
    nlinarith only [hnon]
  have hscale := mul_le_mul_of_nonneg_left hs4 hlam
  apply max_le
  · unfold pekarCenteringPolynomial
    linarith only [hsz,hterm,hscale]
  · positivity

end Spatial.Analysis
