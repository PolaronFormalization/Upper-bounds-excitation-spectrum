import ExcitationUpperBound.Trial.NumberProjectionBound
import ExcitationUpperBound.Energy.Correction.CorrectionGram
import ExcitationUpperBound.Analysis.GramPerturbation

/-! The cross-energy number term is bounded directly in the original Fock space. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open Bosons Analysis
open scoped InnerProductSpace

variable {I J : Type*}

theorem pekarSelectedCrossNumber_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3)
      (R : ℝ) (hR : 0 < R), 1 ≤ R → ∀ (hL : 0 < L), 1 ≤ L →
      ‖⟪pekarLeadingFiberProjection b α P (numberDomainNumber (a.numberTrialMap v)),
        (pekarCorrectionFiberFormInput b bF α P R hR L hL (a.numberTrialMap v)).val⟫_ℂ‖ ≤
        (Real.sqrt (pekarDampedProductGramBound c₀ α *
            (2 * numberDampingHalfConstant (pekarTrialNumberDamping n)) ^ 2) *
          Real.sqrt (4 * pekarCorrectionGramBound c₁ (pekarTrialNumberDamping n) α R)) *
            ‖a.physicalVector v‖ ^ 2 := by
  obtain ⟨c₀,hc₀,hN⟩ := pekarSelectedNumberProjection_norm_sq b n
  let r := pekarTrialNumberDamping n
  have hr0 : 0 < r := pekarTrialNumberDamping_pos n
  have hr1 : r < 1 := pekarTrialNumberDamping_lt_one n
  obtain ⟨c₁,hc₁,hC⟩ := pekarCorrectionFiberFormInput_damped_norm_sq (I := I) b r hr0 hr1
  refine ⟨c₀,hc₀,c₁,hc₁,?_⟩
  intro bF L ε η a v α hα P R hR hR1 hL hL1
  obtain ⟨z,hz,hn⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v) =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z := by
    rw [a.numberTrialMap_embedding]
    exact hz
  have hcorr := hC bF α hα P R hR hR1 L hL hL1 (a.numberTrialMap v) z hΓ
  have hB : 0 ≤ pekarCorrectionGramBound c₁ r α R :=
    pekarCorrectionGramBound_nonneg c₁ r hα.le hR.le
  have hcorr' : ‖(pekarCorrectionFiberFormInput b bF α P R hR L hL
      (a.numberTrialMap v)).val‖ ^ 2 ≤
        (4 * pekarCorrectionGramBound c₁ r α R) * ‖a.physicalVector v‖ ^ 2 := by
    exact hcorr.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) hn 2) hB).trans_eq (by ring))
  have hnum := norm_le_sqrt_mul_of_norm_sq_le
    (pekarLeadingFiberProjection b α P (numberDomainNumber (a.numberTrialMap v)))
    (a.physicalVector v)
    (mul_nonneg (pekarDampedProductGramBound_nonneg c₀ α hα.le) (sq_nonneg _))
    (hN L ε η a v α hα P)
  have hco := norm_le_sqrt_mul_of_norm_sq_le
    (pekarCorrectionFiberFormInput b bF α P R hR L hL (a.numberTrialMap v)).val
    (a.physicalVector v) (mul_nonneg (by norm_num) hB) hcorr'
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hnum hco (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Spatial
