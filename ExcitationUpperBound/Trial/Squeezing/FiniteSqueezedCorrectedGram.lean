import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedLeadingGram
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedCorrectionGram
import ExcitationUpperBound.Trial.PhysicalTrialMap
import ExcitationUpperBound.Analysis.GramPerturbation

/-!
# Full physical Gram estimate for the corrected squeezed trial

The leading overlap estimate is combined with the actual compact
correction norm. Both cross terms and the correction square are controlled
in the original Fock inner product. All coefficient vectors may be complex.
-/

noncomputable section
universe u
set_option maxHeartbeats 1000000

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

/-- Explicit full Gram error, including both physical correction cross terms. -/
def pekarCorrectedGramErrorBound (c₀ c₁ C A p r α R : ℝ) : ℝ :=
  |pekarLeadingGramErrorBound c₀ C A p α| +
    2 * α⁻¹ * Real.sqrt (|pekarGaussianNormalization / α^3| +
      |pekarLeadingGramErrorBound c₀ C A p α|) * Real.sqrt (4 * pekarCorrectionGramBound c₁ r α R) +
    α⁻¹ ^ 2 * (4 * pekarCorrectionGramBound c₁ r α R)

theorem correctedPekarTrialMap_finite_squeezed_value {I J K : Type*} {M q : ℕ}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ) (hd1 : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (v : Fin q → ℂ)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) :
    (correctedPekarTrialMap b₀ bF α P R hR L hL (finiteSqueezedNumberTrialMap b d hd1 x v)).val =
      pekarLeadingFiberProjection b₀ α P
        (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v)) -
      ((α⁻¹ : ℝ) : ℂ) • (pekarCorrectionFiberFormInput b₀ bF α P R hR L hL
        (finiteSqueezedNumberTrialMap b d hd1 x v)).val := by
  change (pekarProductFiberFormInput b₀ α P
    (numberGraphFormInclusion (finiteSqueezedNumberTrialMap b d hd1 x v))).val - _ = _
  rw [finiteSqueezedNumberTrialMap_form, pekarProductFiberFormInput_val]
  rfl

/-- Full off-diagonal Gram estimate for the actual corrected physical
trial map. The remaining momentum premise is the original maximal
phonon momentum bound, uniformly on its actual coefficient space. -/
theorem finiteSqueezedCorrectedTrial_gram_estimate {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {β T p : ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T) (hp : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (M q : ℕ) (K : Type u)
      (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
      (hd1 : ∀ i, d i < 1), (∀ i, 0 ≤ d i) → (∀ i, β ≤ 1-d i) → (∑ i, d i ≤ T) →
      (∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0) →
      ∀ (x : Fin q → (Fin M ⊕ K →₀ ℕ)),
      (∀ i, (finiteModeOccupationEquiv M K (x i)).2 = 0) →
      (∀ i, (x i).sum (fun _ k => k) ≤ m) →
      let Γ := fun v : Fin q → ℂ => numberDomainEmbedding (1/2) (by norm_num)
        (finiteSqueezedTrialMap b d hd1 x v)
      ∀ (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3),
      ‖P‖ ≤ Real.sqrt (2*landauPekarMass) * α →
      ∀ (R : ℝ) (hR : 0 < R), 1 ≤ R → ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (A : ℝ), 0 ≤ A →
      ∀ (hdom : ∀ v : Fin q → ℂ, ∀ j : Fin 3, Γ v ∈ (phononMomentum b₀ j).domain),
      (∀ v, (∑ j : Fin 3, ‖phononMomentum b₀ j ⟨Γ v, hdom v j⟩‖) ≤ A * ‖Γ v‖) →
      ∀ v w : Fin q → ℂ,
      ‖⟪(correctedPekarTrialMap b₀ bF α P R hR L hL (finiteSqueezedNumberTrialMap b d hd1 x v)).val,
        (correctedPekarTrialMap b₀ bF α P R hR L hL (finiteSqueezedNumberTrialMap b d hd1 x w)).val⟫_ℂ -
        ((pekarGaussianNormalization / α^3 : ℝ) : ℂ) * ⟪Γ v, Γ w⟫_ℂ‖ ≤
        pekarCorrectedGramErrorBound c₀ c₁ (finiteSqueezedTrialNumberHalfConstant β T m) A p
          (finiteSqueezingFieldDamping β T m) α R * (‖Γ v‖ * ‖Γ w‖) := by
  obtain ⟨c₀, hc₀, hlead⟩ := finiteSqueezedLeadingFiberProjection_gram_estimate b₀ hβ hT hp hp1 m
  obtain ⟨c₁, hc₁, hcorr⟩ := finiteSqueezedCorrectionFiberProjection_norm_sq (I := I) b₀ hβ hT m
  refine ⟨c₀, hc₀, c₁, hc₁, ?_⟩
  intro bF M q K b d hd1 hd hgap htrace hb x hx hm
  dsimp only
  intro α hα P hP R hR hR1 L hL hL1 A hA hdom hmomentum v w
  let Γ := fun v : Fin q → ℂ => numberDomainEmbedding (1/2) (by norm_num)
    (finiteSqueezedTrialMap b d hd1 x v)
  let F₀ := fun v : Fin q → ℂ => pekarLeadingFiberProjection b₀ α P (Γ v)
  let F₁ := fun v : Fin q → ℂ => (pekarCorrectionFiberFormInput b₀ bF α P R hR L hL
    (finiteSqueezedNumberTrialMap b d hd1 x v)).val
  let E := |pekarLeadingGramErrorBound c₀ (finiteSqueezedTrialNumberHalfConstant β T m) A p α|
  let B := 4 * pekarCorrectionGramBound c₁ (finiteSqueezingFieldDamping β T m) α R
  let s := pekarGaussianNormalization / α^3
  have hG (a e : Fin q → ℂ) : ‖⟪F₀ a,F₀ e⟫_ℂ - (s:ℂ)*⟪Γ a,Γ e⟫_ℂ‖ ≤ E*(‖Γ a‖*‖Γ e‖) := by
    have h := hlead M q K b d hd1 hd hgap htrace hb x hx hm a e α hα P hP A hA (hdom a) (hmomentum a)
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hC (a : Fin q → ℂ) : ‖F₁ a‖^2 ≤ B*‖Γ a‖^2 :=
    hcorr bF M q K b d hd1 hd hgap htrace x hm a α hα P R hR hR1 L hL hL1
  have hB : 0 ≤ B := mul_nonneg (by norm_num)
    (pekarCorrectionGramBound_nonneg c₁ _ hα.le hR.le)
  have hh := gram_perturbation_bound (F₀ v) (F₀ w) (F₁ v) (F₁ w) (Γ v) (Γ w) s E B
    (inv_nonneg.mpr hα.le) (abs_nonneg _) hB (hG v w)
    (norm_sq_le_of_gram_error (F₀ v) (Γ v) s E (by simpa only [pow_two] using hG v v))
    (norm_sq_le_of_gram_error (F₀ w) (Γ w) s E (by simpa only [pow_two] using hG w w))
    (hC v) (hC w)
  rw [correctedPekarTrialMap_finite_squeezed_value, correctedPekarTrialMap_finite_squeezed_value]
  exact hh

end Spatial
