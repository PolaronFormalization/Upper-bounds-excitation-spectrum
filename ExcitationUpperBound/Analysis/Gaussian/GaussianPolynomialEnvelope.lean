module

public import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Spatial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A finite radial polynomial times the physical-scale Gaussian. -/
def gaussianPolynomialEnvelope {m : ℕ} (a : Fin m → ℝ) (b α : ℝ) (x : V) : ℝ :=
  ∑ k : Fin m, a k * (‖x‖ ^ k.val * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2))

theorem gaussianPolynomialEnvelope_integrable {m : ℕ} (a : Fin m → ℝ)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    Integrable (gaussianPolynomialEnvelope (V := V) a b α) := by
  apply integrable_finsetSum
  intro k _
  simpa only [neg_mul] using
    (gaussian_moment_integrable (V := V) k.val (mul_pos hb (sq_pos_of_pos hα))).const_mul (a k)

theorem gaussianPolynomialEnvelope_integral {m : ℕ} (a : Fin m → ℝ)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    (∫ x : V, gaussianPolynomialEnvelope a b α x) =
      ∑ k : Fin m, a k * (α ^ (Module.finrank ℝ V + k.val))⁻¹ * gaussianMoment (V := V) k.val b := by
  unfold gaussianPolynomialEnvelope
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, gaussianMoment_scaled k.val hb hα, mul_assoc]
  · intro k _
    simpa only [neg_mul] using
      (gaussian_moment_integrable (V := V) k.val (mul_pos hb (sq_pos_of_pos hα))).const_mul (a k)

/-- A polynomial Gaussian together with an integrable exterior envelope
gives an actual Bochner integral bound with all powers explicit. -/
theorem gaussian_polynomial_tail_integral_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (a : Fin m → ℝ) {b α η : ℝ} (hb : 0 < b) (hα : 0 < α)
    (g : V → ℝ) (hg : Integrable g) (f : V → E) (hf : AEStronglyMeasurable f)
    (hbound : ∀ᵐ x, ‖f x‖ ≤ gaussianPolynomialEnvelope a b α x + η * g x) :
    Integrable f ∧ ‖∫ x, f x‖ ≤
      (∑ k : Fin m, a k * (α ^ (Module.finrank ℝ V + k.val))⁻¹ * gaussianMoment (V := V) k.val b) +
        η * ∫ x, g x := by
  have hp := gaussianPolynomialEnvelope_integrable (V := V) a hb hα
  have ht := hg.const_mul η
  have hd := hp.add ht
  refine ⟨hd.mono' hf hbound, ?_⟩
  calc
    _ ≤ ∫ x, (gaussianPolynomialEnvelope a b α x + η * g x) :=
      norm_integral_le_of_norm_le hd hbound
    _ = _ := by
      rw [integral_add hp ht, gaussianPolynomialEnvelope_integral a hb hα, integral_const_mul]

end Spatial
