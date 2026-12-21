import ExcitationUpperBound.Variational.GramPowerBounds
import ExcitationUpperBound.Variational.SelectedTrialSpace

/-! Gaussian norm bounds and the dimension of the actual selected
corrected physical trial spaces at the matched cutoff. -/

noncomputable section
open Filter
open scoped InnerProductSpace BigOperators Classical Topology
set_option maxRecDepth 4000
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace Spatial
open Analysis Bosons

/-- The concrete corrected physical Gram error has one fixed coefficient
at the matched cutoff. Its constant is independent of the chosen finite
squeezing tail and of the momentum in the prescribed ball. -/
theorem pekarSelectedEuclideanTrial_matched_gram_bound {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p<1) :
    ∃ D : ℝ, 0≤D ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (P : Spatial.EuclideanSpace3), ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ∀ v w : PekarTrialCoefficientSpace n,
      ‖⟪(a.euclideanTrialMap b₀ bF α P α (zero_lt_one.trans_le hα)
          (zero_lt_one.trans_le hα) v).val,
        (a.euclideanTrialMap b₀ bF α P α (zero_lt_one.trans_le hα)
          (zero_lt_one.trans_le hα) w).val⟫_ℂ-
        ((pekarGaussianNormalization/α^3 : ℝ):ℂ)*⟪v,w⟫_ℂ‖≤
        D*α^(-3-p/2)*‖v‖*‖w‖ := by
  obtain ⟨c₀,hc₀,c₁,hc₁,A,hA,hgram⟩ :=
    pekarSelectedEuclideanTrial_gram_estimate (I := I) b₀ n hp hp1
  have hC : 0≤finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap
      pekarResponseTraceBound (pekarTrialParticleBound n) := Real.sqrt_nonneg _
  obtain ⟨D,hD,hbound⟩ := pekarCorrectedGramErrorBound_matched_bound hc₀ hc₁ hC hA hp hp1.le
    (finiteSqueezingFieldDamping pekarTrialSqueezingGap pekarResponseTraceBound (pekarTrialParticleBound n))
  refine ⟨D,hD,fun bF α hα ε η a P hP v w => ?_⟩
  have hαpos := zero_lt_one.trans_le hα
  exact (hgram bF α hαpos hα ε η a α hαpos P hP α hαpos hα v w).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbound α hα) (norm_nonneg v)) (norm_nonneg w))

/-- Any strictly decaying relative Gram error is eventually less than
one half of its positive Gaussian normalization. -/
theorem exists_matchedGram_threshold {c D p : ℝ} (hc : 0<c) (hp : 0<p) :
    ∃ A : ℝ, 1≤A ∧ ∀ α : ℝ, A≤α →
      D*α^(-3-p/2)≤(c/2)*α^(-3:ℝ) := by
  have hdecay : Tendsto (fun α : ℝ => D*α^(-(p/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => D) atTop (𝓝 D)).mul
        (tendsto_rpow_neg_atTop (by positivity : 0<p/2))
  have hev : ∀ᶠ α : ℝ in atTop, D*α^(-(p/2))<c/2 :=
    hdecay.eventually (gt_mem_nhds (by positivity))
  obtain ⟨A,hA⟩ := eventually_atTop.mp hev
  refine ⟨max 1 A,le_max_left _ _,fun α hα => ?_⟩
  have hαone : 1≤α := (le_max_left _ _).trans hα
  have hαpos : 0<α := zero_lt_one.trans_le hαone
  have hh := mul_le_mul_of_nonneg_right (hA α ((le_max_right _ _).trans hα)).le
    (Real.rpow_nonneg hαpos.le (-3))
  calc
    _ = (D*α^(-(p/2)))*α^(-3:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hαpos]
      congr 2
      ring
    _ ≤ _ := hh

/-- Exact Gaussian scaling of the concrete corrected trial norm, with an
explicit rate for the residual and a positive lower bound. -/
theorem pekarSelectedEuclideanTrial_matched_norm_bounds {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    ∃ D : ℝ, 0≤D ∧ ∃ A : ℝ, 1≤A ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α), A≤α →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (P : Spatial.EuclideanSpace3), ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ∀ v : PekarTrialCoefficientSpace n,
      let S := a.euclideanTrialMap b₀ bF α P α (zero_lt_one.trans_le hα)
        (zero_lt_one.trans_le hα)
      |‖(S v).val‖^2-(pekarGaussianNormalization/α^3)*‖v‖^2|≤
          D*α^(-3-p/2)*‖v‖^2 ∧
      (pekarGaussianNormalization/(2*α^3))*‖v‖^2≤‖(S v).val‖^2 ∧
      ‖(S v).val‖^2≤(3*pekarGaussianNormalization/(2*α^3))*‖v‖^2 := by
  obtain ⟨D,hD,hgram⟩ := pekarSelectedEuclideanTrial_matched_gram_bound (I := I) b₀ n hp.le hp1
  obtain ⟨A,hA,hsmall⟩ := exists_matchedGram_threshold (D := D) pekarGaussianNormalization_pos hp
  refine ⟨D,hD,A,hA,fun bF α hαone hα ε η a P hP v => ?_⟩
  have hαpos := zero_lt_one.trans_le hαone
  let S := a.euclideanTrialMap b₀ bF α P α hαpos hαpos
  let U : PekarTrialCoefficientSpace n →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace :=
    (jointMomentumNumber b₀).domain.subtype.comp S
  have hG : ∀ v w, ‖⟪U v,U w⟫_ℂ-((pekarGaussianNormalization/α^3:ℝ):ℂ)*⟪v,w⟫_ℂ‖≤
      (D*α^(-3-p/2))*‖v‖*‖w‖ := hgram bF α hαone ε η a P hP
  have hhalf : D*α^(-3-p/2)≤(pekarGaussianNormalization/α^3)/2 := by
    have hh := hsmall α hα
    have heq : (pekarGaussianNormalization/2)*α^(-3:ℝ)=
        (pekarGaussianNormalization/α^3)/2 := by
      simp only [div_eq_mul_inv, inverse_nat_power_eq_rpow α hαpos 3]
      norm_num
      ring
    exact hh.trans_eq heq
  have hn := trialMap_norm_sq_bounds_of_error_le_half U (pekarGaussianNormalization/α^3)
    (D*α^(-3-p/2)) hG hhalf v
  refine ⟨trialMap_norm_sq_error_le U (pekarGaussianNormalization/α^3) _ hG v,?_,?_⟩
  · convert hn.1 using 1 <;> first | rfl | ring
  · convert hn.2 using 1 <;> first | rfl | ring

end Spatial
