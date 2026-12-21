import ExcitationUpperBound.Fock.Number.NumberDampedFieldBounds
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedCorrectionGram

/-! Global localization of field-inserted kernels for the actual squeezed trials. -/

noncomputable section
universe u

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

/-- A field insertion preserves global localization with a constant uniform
in the squeezing dimension, cutoff and physical momentum. -/
theorem finiteSqueezedTrial_field_gaussian_bound {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {β T : ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M q : ℕ) (K : Type u)
      (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ) (hd1 : ∀ i, d i < 1),
      (∀ i, 0 ≤ d i) → (∀ i, β ≤ 1-d i) → (∑ i, d i ≤ T) →
      ∀ (x : Fin q → (Fin M ⊕ K →₀ ℕ)), (∀ i, (x i).sum (fun _ k => k) ≤ m) →
      ∀ (v w : Fin q → ℂ) (α : ℝ) (P y z : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson),
      ‖⟪ordinaryFieldHalfMap f (finiteSqueezedTrialMap b d hd1 x v),
        fockTranslation b₀ z (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w)))⟫_ℂ‖ ≤
        (4*numberDampedFieldConstant (finiteSqueezingFieldDamping β T m))*‖f‖*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*
          ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v)‖*
          ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w)‖ := by
  let r := finiteSqueezingFieldDamping β T m
  have hr0 : 0 < r := finiteSqueezingFieldDamping_pos β T m
  have hr1 : r < 1 := finiteSqueezingFieldDamping_lt_one hβ hT m
  have hr : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  obtain ⟨c,hc,h⟩ := pekarRelativeWeyl_translated_gaussian_bound b₀ r hr
  refine ⟨c,hc,?_⟩
  intro M q K b d hd1 hd hgap htrace x hm v w α P y z f
  obtain ⟨zv,hzv,hnv⟩ := finiteSqueezedTrialMap_exists_damping_preimage b d hd1 hβ hd hgap htrace x m hm v
  obtain ⟨zw,hzw,hnw⟩ := finiteSqueezedTrialMap_exists_damping_preimage b d hd1 hβ hd hgap htrace x m hm w
  have hv : numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v) =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) zv := by
    simpa only [r, finiteSqueezingFieldDamping_square] using hzv.symm
  have hw : numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w) =
      numberDamping r hr.le (numberDamping r hr.le zw) := by
    rw [numberDamping_mul]
    simpa only [r, finiteSqueezingFieldDamping_square] using hzw.symm
  rw [← numberDampedFieldPreimage_identity r hr0 hr1 f zv _ hv, hw]
  have hb := h α P y z (numberDampedFieldPreimage r hr0.le hr1 f zv) (numberDamping r hr.le zw)
  have hn0 := (numberDampedFieldPreimage_norm r hr0.le hr1 f zv).trans
    (mul_le_mul_of_nonneg_left hnv
      (mul_nonneg (numberDampedFieldConstant_nonneg hr0.le) (norm_nonneg _)))
  have hn1 := (numberDamping_norm_apply_le r hr.le zw).trans hnw
  apply hb.trans
  calc
    _ ≤ Real.exp (-c*α^2*min (‖y‖^2) 1) *
        (numberDampedFieldConstant r*‖f‖*(2*‖numberDomainEmbedding (1/2) (by norm_num)
          (finiteSqueezedTrialMap b d hd1 x v)‖)) *
        (2*‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w)‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn0 (Real.exp_pos _).le) hn1
        (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg
          (mul_nonneg (numberDampedFieldConstant_nonneg hr0.le) (norm_nonneg _)) (by positivity)))
    _ = _ := by rw [← hw]; dsimp only [r]; ring

end Spatial
