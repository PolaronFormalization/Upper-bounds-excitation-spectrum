import ExcitationUpperBound.Analysis.ScaledGaussianEnvelopes
import ExcitationUpperBound.Variational.GramPowerBounds

/-! Integration of a polynomial Gaussian on a fixed neighborhood and an
exponentially small integrable envelope on its complement. -/
noncomputable section
set_option maxHeartbeats 300000
namespace Spatial
open MeasureTheory Analysis

theorem gaussian_exterior_split {b α ρ : ℝ} (hb : 0≤b) (hα : 1≤α)
    (hρ : 0≤ρ) (y : Spatial.EuclideanSpace3) (hy : ρ≤‖y‖) :
    Real.exp (-b*α^2*‖y‖^2)≤
      Real.exp (-(b*ρ^2/2)*α^2)*Real.exp (-(b/2)*‖y‖^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : ρ^2≤‖y‖^2 := by nlinarith [norm_nonneg y]
  have hα2 : 1≤α^2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0≤b*α^2/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hα2 (show 0≤b*‖y‖^2/2 by positivity)
  nlinarith only [h1,h2]

theorem gaussian_local_exterior_integral_bound
    (m : ℕ) {d e C t ρ : ℝ} (hd : 0<d) (he : 0<e) (hC : 0≤C) (ht : t≤2)
    (T : Spatial.EuclideanSpace3 → ℝ) (hT : ∀ y,0≤T y) (hTint : Integrable T) :
    ∃ K : ℝ,0≤K ∧ ∀ (α : ℝ),1≤α → ∀ (B : ℝ),0≤B → ∀ f : Spatial.EuclideanSpace3 → ℂ,
      (∀ y,‖y‖≤ρ → ‖f y‖≤C*α^(-t/2)*scaledGaussianEnvelope m d α y*B) →
      (∀ y,ρ≤‖y‖ → ‖f y‖≤Real.exp (-e*α^2)*T y*B) →
      ‖∫ y,f y‖≤K*α^(-3-t/2)*B := by
  obtain ⟨D,hD,htail⟩ := exists_gaussian_inverse_power_bound 4 he
  let M := (2:ℝ)^m*(gaussianMoment (V:=Spatial.EuclideanSpace3) 0 d+gaussianMoment (V:=Spatial.EuclideanSpace3) m d)
  let S := ∫ y,T y
  have hM : 0≤M := by dsimp only [M];positivity [gaussianMoment_nonneg (V:=Spatial.EuclideanSpace3) 0 d,gaussianMoment_nonneg (V:=Spatial.EuclideanSpace3) m d]
  have hS : 0≤S := integral_nonneg hT
  refine ⟨C*M+D*S,by positivity,?_⟩
  intro α hα B hB f hlocal hexterior
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  let g : Spatial.EuclideanSpace3 → ℝ := fun y =>
    (C*α^(-t/2)*scaledGaussianEnvelope m d α y+Real.exp (-e*α^2)*T y)*B
  have hp := scaledGaussianEnvelope_integrable_and_integral_bound (V:=Spatial.EuclideanSpace3) m hd hα0
  have hi1 := hp.1.const_mul (C*α^(-t/2))
  have hi2 := hTint.const_mul (Real.exp (-e*α^2))
  have hg : Integrable g := (hi1.add hi2).mul_const B
  have hpoint (y : Spatial.EuclideanSpace3) : ‖f y‖≤g y := by
    by_cases hy : ‖y‖≤ρ
    · exact (hlocal y hy).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hT y))) hB)
    · exact (hexterior y (le_of_not_ge hy)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (show 0≤C*α^(-t/2)*scaledGaussianEnvelope m d α y by
          positivity [scaledGaussianEnvelope_nonneg m d hα0.le y])) hB)
  apply (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpoint)).trans
  change (∫ y,(C*α^(-t/2)*scaledGaussianEnvelope m d α y+Real.exp (-e*α^2)*T y)*B)≤_
  rw [integral_mul_const,integral_add hi1 hi2,integral_const_mul,integral_const_mul]
  have hmoment : (∫ y : Spatial.EuclideanSpace3,scaledGaussianEnvelope m d α y)≤M*(α^3)⁻¹ := by
    simpa only [Spatial.EuclideanSpace3,finrank_euclideanSpace_fin] using hp.2
  have h1 := mul_le_mul_of_nonneg_left hmoment (show 0≤C*α^(-t/2) by positivity)
  have hmuleq : α^(-t/2)*(α^3)⁻¹=α^(-3-t/2) := by
    rw [rpow_mul_inverse_nat_power α (-t/2) hα0 3]
    congr 1
    norm_num
    <;> ring
  have hmain : C*α^(-t/2)*(∫ y : Spatial.EuclideanSpace3,scaledGaussianEnvelope m d α y)≤C*M*α^(-3-t/2) := by
    apply h1.trans_eq
    calc
      _ = C*M*(α^(-t/2)*(α^3)⁻¹) := by ring
      _ = _ := by rw [hmuleq]
  have hpower : α^(-4:ℝ)≤α^(-3-t/2) := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have h2 := mul_le_mul_of_nonneg_right ((htail α hα0).trans
    (mul_le_mul_of_nonneg_left hpower hD)) hS
  exact (mul_le_mul_of_nonneg_right (add_le_add hmain h2) hB).trans_eq (by dsimp only [S];ring)

end Spatial
