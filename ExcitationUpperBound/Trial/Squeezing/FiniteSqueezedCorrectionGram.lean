import ExcitationUpperBound.Energy.Correction.CorrectionGram
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezedNumberTrial

/-! Uniform correction norms for the entire actual finite squeezed trial space. -/

noncomputable section
universe u

namespace Spatial

open Bosons Analysis
open scoped BigOperators

/-- Half the established exponential number radius remains after one field. -/
def finiteSqueezingFieldDamping (β T : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-finiteSqueezingExponentialRadius β T m / 2)

theorem finiteSqueezingFieldDamping_pos (β T : ℝ) (m : ℕ) :
    0 < finiteSqueezingFieldDamping β T m := Real.exp_pos _

theorem finiteSqueezingFieldDamping_lt_one {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    finiteSqueezingFieldDamping β T m < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have h := finiteSqueezingExponentialRadius_pos hβ hT m
  linarith

theorem finiteSqueezingFieldDamping_square (β T : ℝ) (m : ℕ) :
    finiteSqueezingFieldDamping β T m * finiteSqueezingFieldDamping β T m =
      Real.exp (-finiteSqueezingExponentialRadius β T m) := by
  rw [finiteSqueezingFieldDamping, ← Real.exp_add]
  congr 1
  ring

/-- All concrete exponential-number and singular-field estimates are now
inserted. No momentum-domain or kernel premise occurs in this correction bound. -/
theorem finiteSqueezedCorrectionFiberProjection_norm_sq {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {β T : ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (M q : ℕ) (K : Type u) (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
      (d : Fin M → ℝ) (hd1 : ∀ i, d i < 1),
      (∀ i, 0 ≤ d i) → (∀ i, β ≤ 1 - d i) → (∑ i, d i ≤ T) →
      ∀ (x : Fin q → (Fin M ⊕ K →₀ ℕ)), (∀ i, (x i).sum (fun _ k => k) ≤ m) →
      ∀ (v : Fin q → ℂ) (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3)
      (R : ℝ) (hR : 0 < R), 1 ≤ R → ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ‖(pekarCorrectionFiberFormInput b₀ bF α P R hR L hL
        (finiteSqueezedNumberTrialMap b d hd1 x v)).val‖ ^ 2 ≤
        (4 * pekarCorrectionGramBound c (finiteSqueezingFieldDamping β T m) α R) *
          ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v)‖ ^ 2 := by
  let r := finiteSqueezingFieldDamping β T m
  have hr0 : 0 < r := finiteSqueezingFieldDamping_pos β T m
  have hr1 : r < 1 := finiteSqueezingFieldDamping_lt_one hβ hT m
  obtain ⟨c, hc, hcorr⟩ := pekarCorrectionFiberFormInput_damped_norm_sq (I := I) b₀ r hr0 hr1
  refine ⟨c, hc, ?_⟩
  intro bF M q K b d hd1 hd hgap htrace x hm v α hα P R hR hR1 L hL hL1
  obtain ⟨z, hz, hznorm⟩ := finiteSqueezedTrialMap_exists_damping_preimage b d hd1 hβ hd hgap htrace x m hm v
  have hΓ : numberDomainEmbedding 1 zero_le_one (finiteSqueezedNumberTrialMap b d hd1 x v) =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z := by
    rw [finiteSqueezedNumberTrialMap_embedding]
    simpa only [r, finiteSqueezingFieldDamping_square] using hz.symm
  have h := hcorr bF α hα P R hR hR1 L hL hL1 (finiteSqueezedNumberTrialMap b d hd1 x v) z hΓ
  apply h.trans
  have hn : ‖z‖ ^ 2 ≤ 4 *
      ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v)‖ ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg z) hznorm 2
    nlinarith only [hh]
  exact (mul_le_mul_of_nonneg_left hn (pekarCorrectionGramBound_nonneg c r hα.le hR.le)).trans_eq (by ring)

end Spatial
