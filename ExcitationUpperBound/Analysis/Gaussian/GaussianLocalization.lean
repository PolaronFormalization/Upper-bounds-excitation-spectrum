module
public import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr

/-!
# Gaussian localization with an explicit exterior tail

These estimates keep the exterior exponential tail, since the physical
translation exponent is bounded at infinity. Integrability is proved from
Gaussian moments and an integrable envelope, before an integral is bounded.
-/

public section

open MeasureTheory

namespace Spatial

/-- The elementary mean-value estimate for decaying exponentials. -/
theorem abs_exp_neg_sub_exp_neg_le (u v : ℝ) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| * Real.exp (-min u v) := by
  wlog huv : u ≤ v generalizing u v
  · simpa only [abs_sub_comm, min_comm] using this v u (le_of_not_ge huv)
  rw [min_eq_left huv, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
    abs_of_nonpos (sub_nonpos.mpr huv)]
  have h := Real.add_one_le_exp (u - v)
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-u)).le
  have he : Real.exp (-v) = Real.exp (-u) * Real.exp (u - v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he] at hm
  nlinarith only [hm]

/-- Local quadratic coercivity converts an exponent error into a Gaussian
error with its explicit polynomial factor. -/
theorem gaussian_exponent_difference_bound
    {B b c D₂ D₄ s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hB : c * r ^ 2 ≤ B) (hb : c ≤ b)
    (hD : |B - b * r ^ 2| ≤ D₂ * r ^ 2 + D₄ * r ^ 4) :
    |Real.exp (-(s ^ 2 * B)) - Real.exp (-b * s ^ 2 * r ^ 2)| ≤
      s ^ 2 * (D₂ * r ^ 2 + D₄ * r ^ 4) * Real.exp (-c * s ^ 2 * r ^ 2) := by
  have hmin : c * s ^ 2 * r ^ 2 ≤ min (s ^ 2 * B) (b * s ^ 2 * r ^ 2) := by
    apply le_min
    · nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg s)]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg s)) (sq_nonneg r)
  have hpoly : 0 ≤ D₂ * r ^ 2 + D₄ * r ^ 4 := (abs_nonneg _).trans hD
  have hdiff : |s ^ 2 * B - b * s ^ 2 * r ^ 2| ≤ s ^ 2 * (D₂ * r ^ 2 + D₄ * r ^ 4) := by
    have he : s ^ 2 * B - b * s ^ 2 * r ^ 2 = s ^ 2 * (B - b * r ^ 2) := by ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left hD (sq_nonneg s)
  have he : -(b * s ^ 2 * r ^ 2) = -b * s ^ 2 * r ^ 2 := by ring
  rw [← he]
  calc
    _ ≤ |s ^ 2 * B - b * s ^ 2 * r ^ 2| * Real.exp (-min (s ^ 2 * B) (b * s ^ 2 * r ^ 2)) :=
      abs_exp_neg_sub_exp_neg_le _ _
    _ ≤ (s ^ 2 * (D₂ * r ^ 2 + D₄ * r ^ 4)) * Real.exp (-(c * s ^ 2 * r ^ 2)) :=
      mul_le_mul hdiff (Real.exp_le_exp.mpr (neg_le_neg hmin)) (Real.exp_pos _).le
        (mul_nonneg (sq_nonneg s) hpoly)
    _ = _ := by congr 2 <;> ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Pointwise localization into a full Gaussian plus the exterior tail. -/
theorem localized_exponential_envelope_bound
    (B g : V → ℝ) (m : ℕ) {c s G : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hG : 0 ≤ G)
    (hsep : ∀ x, c * min (‖x‖ ^ 2) 1 ≤ B x)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ G) (x : V) :
    ‖x‖ ^ m * g x * Real.exp (-(s ^ 2 * B x)) ≤
      G * (‖x‖ ^ m * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2)) +
      Real.exp (-c * s ^ 2) * (‖x‖ ^ m * g x) := by
  have hpow : 0 ≤ ‖x‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hweight : 0 ≤ ‖x‖ ^ m * g x := mul_nonneg hpow (hg x).1
  by_cases hx : ‖x‖ ^ 2 ≤ 1
  · have hb := hsep x
    rw [min_eq_left hx] at hb
    have he : Real.exp (-(s ^ 2 * B x)) ≤ Real.exp (-c * s ^ 2 * ‖x‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg s)]
    have hmain : ‖x‖ ^ m * g x * Real.exp (-(s ^ 2 * B x)) ≤
        G * (‖x‖ ^ m * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2)) := by
      calc
        _ ≤ (‖x‖ ^ m * G) * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg x).2 hpow) he (Real.exp_pos _).le
            (mul_nonneg hpow hG)
        _ = _ := by ring
    exact hmain.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hweight))
  · have hb := hsep x
    rw [min_eq_right (le_of_not_ge hx), mul_one] at hb
    have he : Real.exp (-(s ^ 2 * B x)) ≤ Real.exp (-c * s ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg s)]
    have ht := mul_le_mul_of_nonneg_left he hweight
    calc
      _ ≤ Real.exp (-c * s ^ 2) * (‖x‖ ^ m * g x) := ht.trans_eq (mul_comm _ _)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hG (mul_nonneg hpow (Real.exp_pos _).le))

/-- The localization estimate includes both Bochner integrability and the
exact dimension-plus-degree Gaussian power. -/
theorem gaussian_localized_integrable_and_integral_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : V → E) (hf : AEStronglyMeasurable f)
    (B g : V → ℝ) (m : ℕ) {c s G : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hG : 0 ≤ G)
    (hsep : ∀ x, c * min (‖x‖ ^ 2) 1 ≤ B x)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ G)
    (hint : Integrable (fun x : V => ‖x‖ ^ m * g x))
    (hbound : ∀ᵐ x, ‖f x‖ ≤ ‖x‖ ^ m * g x * Real.exp (-(s ^ 2 * B x))) :
    Integrable f ∧ ‖∫ x, f x‖ ≤
      G * (s ^ (Module.finrank ℝ V + m))⁻¹ * gaussianMoment (V := V) m c +
      Real.exp (-c * s ^ 2) * ∫ x, ‖x‖ ^ m * g x := by
  have hgauss : Integrable (fun x : V => G * (‖x‖ ^ m * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2))) := by
    simpa only [neg_mul] using
      (gaussian_moment_integrable (V := V) m (mul_pos hc (sq_pos_of_pos hs))).const_mul G
  have htail := hint.const_mul (Real.exp (-c * s ^ 2))
  have hdom := hgauss.add htail
  have hpoint : ∀ᵐ x : V, ‖f x‖ ≤
      G * (‖x‖ ^ m * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2)) +
      Real.exp (-c * s ^ 2) * (‖x‖ ^ m * g x) := by
    filter_upwards [hbound] with x hx
    exact hx.trans (localized_exponential_envelope_bound B g m hc hs hG hsep hg x)
  refine ⟨hdom.mono' hf hpoint, ?_⟩
  calc
    _ ≤ ∫ x, (G * (‖x‖ ^ m * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2)) +
        Real.exp (-c * s ^ 2) * (‖x‖ ^ m * g x)) :=
      norm_integral_le_of_norm_le hdom hpoint
    _ = _ := by
      rw [integral_add hgauss htail, integral_const_mul, integral_const_mul,
        gaussianMoment_scaled m hc hs, mul_assoc]

/-- The global exponential comparison retains a separate exterior tail.
The local exponent may have both a small quadratic correction and a
quartic correction. -/
theorem gaussian_exponent_comparison_global
    {B b c D₂ D₄ s r : ℝ} (hc : 0 < c) (hs : 0 < s) (hr : 0 ≤ r)
    (hb : c ≤ b) (h₂ : 0 ≤ D₂) (h₄ : 0 ≤ D₄)
    (hsep : c * min (r ^ 2) 1 ≤ B)
    (hlocal : r ^ 2 ≤ 1 → |B - b * r ^ 2| ≤ D₂ * r ^ 2 + D₄ * r ^ 4) :
    |Real.exp (-(s ^ 2 * B)) - Real.exp (-b * s ^ 2 * r ^ 2)| ≤
      s ^ 2 * (D₂ * r ^ 2 + D₄ * r ^ 4) * Real.exp (-c * s ^ 2 * r ^ 2) +
        2 * Real.exp (-c * s ^ 2) := by
  have hpoly : 0 ≤ s ^ 2 * (D₂ * r ^ 2 + D₄ * r ^ 4) * Real.exp (-c * s ^ 2 * r ^ 2) := by positivity
  by_cases hr1 : r ^ 2 ≤ 1
  · have hB := hsep
    rw [min_eq_left hr1] at hB
    exact (gaussian_exponent_difference_bound hs.le hr hB hb (hlocal hr1)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hr1' : 1 ≤ r ^ 2 := le_of_not_ge hr1
    have hB : c ≤ B := by simpa only [min_eq_right hr1', mul_one] using hsep
    have hcr : c ≤ c * r ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1' hc.le
    have hb' : c ≤ b * r ^ 2 := hcr.trans
      (mul_le_mul_of_nonneg_right hb (sq_nonneg r))
    have he₁ : Real.exp (-(s ^ 2 * B)) ≤ Real.exp (-c * s ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg s)]
    have he₂ : Real.exp (-b * s ^ 2 * r ^ 2) ≤ Real.exp (-c * s ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb' (sq_nonneg s)]
    have h := abs_sub_le (Real.exp (-(s ^ 2 * B))) 0 (Real.exp (-b * s ^ 2 * r ^ 2))
    simp only [sub_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)] at h
    linarith only [h, he₁, he₂, hpoly]

/-- Full weighted Gaussian comparison. Its coefficients display the two
Gaussian moments explicitly; substituting the localization scale gives
the powers used in the Gram and energy estimates. -/
theorem gaussian_comparison_integrable_and_integral_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : V → E) (hf : AEStronglyMeasurable f)
    (B g : V → ℝ) (m : ℕ) {c b s G D₂ D₄ : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hb : c ≤ b) (hG : 0 ≤ G)
    (h₂ : 0 ≤ D₂) (h₄ : 0 ≤ D₄)
    (hsep : ∀ x, c * min (‖x‖ ^ 2) 1 ≤ B x)
    (hlocal : ∀ x, ‖x‖ ^ 2 ≤ 1 → |B x - b * ‖x‖ ^ 2| ≤ D₂ * ‖x‖ ^ 2 + D₄ * ‖x‖ ^ 4)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ G)
    (hint : Integrable (fun x : V => ‖x‖ ^ m * g x))
    (hbound : ∀ᵐ x, ‖f x‖ ≤ ‖x‖ ^ m * g x *
      |Real.exp (-(s ^ 2 * B x)) - Real.exp (-b * s ^ 2 * ‖x‖ ^ 2)|) :
    Integrable f ∧ ‖∫ x, f x‖ ≤
      (G * s ^ 2 * D₂) * (s ^ (Module.finrank ℝ V + (m + 2)))⁻¹ * gaussianMoment (V := V) (m + 2) c +
      (G * s ^ 2 * D₄) * (s ^ (Module.finrank ℝ V + (m + 4)))⁻¹ * gaussianMoment (V := V) (m + 4) c +
      (2 * Real.exp (-c * s ^ 2)) * ∫ x, ‖x‖ ^ m * g x := by
  let q₂ : V → ℝ := fun x => (G * s ^ 2 * D₂) * (‖x‖ ^ (m + 2) * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2))
  let q₄ : V → ℝ := fun x => (G * s ^ 2 * D₄) * (‖x‖ ^ (m + 4) * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2))
  let tail : V → ℝ := fun x => (2 * Real.exp (-c * s ^ 2)) * (‖x‖ ^ m * g x)
  have hi₂ : Integrable q₂ := by
    simpa only [q₂, neg_mul] using
      (gaussian_moment_integrable (V := V) (m + 2) (mul_pos hc (sq_pos_of_pos hs))).const_mul (G * s ^ 2 * D₂)
  have hi₄ : Integrable q₄ := by
    simpa only [q₄, neg_mul] using
      (gaussian_moment_integrable (V := V) (m + 4) (mul_pos hc (sq_pos_of_pos hs))).const_mul (G * s ^ 2 * D₄)
  have hit : Integrable tail := hint.const_mul _
  have hdom := (hi₂.add hi₄).add hit
  have hpoint : ∀ᵐ x : V, ‖f x‖ ≤ q₂ x + q₄ x + tail x := by
    filter_upwards [hbound] with x hx
    have he := gaussian_exponent_comparison_global hc hs (norm_nonneg x) hb h₂ h₄ (hsep x) (hlocal x)
    have hwt : 0 ≤ ‖x‖ ^ m * g x := mul_nonneg (pow_nonneg (norm_nonneg _) _) (hg x).1
    have hpoly : 0 ≤ s ^ 2 * (D₂ * ‖x‖ ^ 2 + D₄ * ‖x‖ ^ 4) * Real.exp (-c * s ^ 2 * ‖x‖ ^ 2) := by positivity
    have hGbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg x).2 (pow_nonneg (norm_nonneg x) m)) hpoly
    calc
      _ ≤ ‖x‖ ^ m * g x * (s ^ 2 * (D₂ * ‖x‖ ^ 2 + D₄ * ‖x‖ ^ 4) *
          Real.exp (-c * s ^ 2 * ‖x‖ ^ 2) + 2 * Real.exp (-c * s ^ 2)) :=
        hx.trans (mul_le_mul_of_nonneg_left he hwt)
      _ ≤ ‖x‖ ^ m * G * (s ^ 2 * (D₂ * ‖x‖ ^ 2 + D₄ * ‖x‖ ^ 4) *
          Real.exp (-c * s ^ 2 * ‖x‖ ^ 2)) +
          ‖x‖ ^ m * g x * (2 * Real.exp (-c * s ^ 2)) := by
        rw [mul_add]
        exact add_le_add hGbound (le_refl _)
      _ = q₂ x + q₄ x + tail x := by
        simp only [q₂, q₄, tail, pow_add]
        ring
  refine ⟨hdom.mono' hf hpoint, ?_⟩
  calc
    _ ≤ ∫ x, (q₂ x + q₄ x + tail x) := norm_integral_le_of_norm_le hdom hpoint
    _ = _ := by
      have hi24 : Integrable (fun x : V => q₂ x + q₄ x) := hi₂.add hi₄
      rw [integral_add hi24 hit, integral_add hi₂ hi₄]
      simp only [q₂, q₄, tail, integral_const_mul,
        gaussianMoment_scaled (m + 2) hc hs, gaussianMoment_scaled (m + 4) hc hs]
      ring

end Spatial
