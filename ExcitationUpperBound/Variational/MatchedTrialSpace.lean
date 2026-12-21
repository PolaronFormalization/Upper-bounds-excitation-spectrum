import ExcitationUpperBound.Variational.SelectedGramBounds

/-! The concrete finite-dimensional physical trial spaces used in the
parabolic min–max argument. All spaces, norm estimates, and effective
energy estimates are constructed from the actual Pekar response operator. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
namespace Spatial
open Analysis Bosons

/-- A matched physical trial space exists with its full effective energy,
Gaussian norm scale, injectivity, and exact dimension already established.
The finite squeezing tail is chosen as α⁻¹/²; its dimension may depend on α. -/
theorem exists_matched_trial_space {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    ∃ C : ℝ, 0≤C ∧ ∃ D : ℝ, 0≤D ∧ ∃ A : ℝ, 1≤A ∧
      ∀ (α : ℝ) (hα : 1≤α), A≤α →
      ∃ εfrequency : ℝ, 0≤εfrequency ∧
      ∃ a : PekarCutoffTrialSelection n α εfrequency (α^(-1/2:ℝ)),
        (∀ v : PekarTrialCoefficientSpace n,
          numberQuadraticEnergy (pekarCutoffComplexBasis α) (pekarCutoffResponseWeight α)
            (a.trialMap (pekarTrialCoefficientValues n v))-(3/2)*‖v‖^2≤
          (pekarBogoliubovCorrection+pekarOccupationLevel n+C*α^(-1/2:ℝ))*‖v‖^2) ∧
        ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (P : Spatial.EuclideanSpace3),
          ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
        let S := a.euclideanTrialMap b₀ bF α P α (zero_lt_one.trans_le hα) (zero_lt_one.trans_le hα)
        (∀ v : PekarTrialCoefficientSpace n,
          |‖(S v).val‖^2-(pekarGaussianNormalization/α^3)*‖v‖^2|≤
              D*α^(-3-p/2)*‖v‖^2 ∧
          (pekarGaussianNormalization/(2*α^3))*‖v‖^2≤‖(S v).val‖^2 ∧
          ‖(S v).val‖^2≤(3*pekarGaussianNormalization/(2*α^3))*‖v‖^2) ∧
        Function.Injective S ∧ Module.finrank ℂ (LinearMap.range S)=n+1 := by
  obtain ⟨Cf,hCf,Ce,hCe,L₀,hL₀,henergy⟩ := pekarFiniteSqueezedTrial_effective_upper_bound n
  obtain ⟨D,hD,A,hA,hnorm⟩ := pekarSelectedEuclideanTrial_matched_norm_bounds (I := I) b₀ n hp hp1
  refine ⟨Ce+1,by positivity,D,hD,max L₀ A,hL₀.trans (le_max_left _ _),?_⟩
  intro α hα hlarge
  have hαpos := zero_lt_one.trans_le hα
  have hlargeL : L₀≤α := (le_max_left _ _).trans hlarge
  have hlargeA : A≤α := (le_max_right _ _).trans hlarge
  obtain ⟨a,ha⟩ := henergy α hlargeL (α^(-1/2:ℝ)) (Real.rpow_pos_of_pos hαpos _)
  refine ⟨Cf/Real.sqrt α,div_nonneg hCf.le (Real.sqrt_nonneg α),a,?_,?_⟩
  · intro v
    have he := ha (pekarTrialCoefficientValues n v)
    change numberQuadraticEnergy (pekarCutoffComplexBasis α) (pekarCutoffResponseWeight α)
        (a.trialMap (pekarTrialCoefficientValues n v))≤
      (pekarBogoliubovCorrection+3/2+pekarOccupationLevel n+Ce/Real.sqrt α+α^(-1/2:ℝ))*
        ‖a.squeezedCoefficientIsometry v‖^2 at he
    rw [LinearIsometry.norm_map] at he
    have hs : Ce/Real.sqrt α+α^(-1/2:ℝ)=(Ce+1)*α^(-1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg hαpos.le]
      norm_num
      ring
    nlinarith only [he,hs]
  · intro bF P hP
    let S := a.euclideanTrialMap b₀ bF α P α hαpos hαpos
    let U : PekarTrialCoefficientSpace n →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace :=
      (jointMomentumNumber b₀).domain.subtype.comp S
    have hn := hnorm bF α hα hlargeA (Cf/Real.sqrt α) (α^(-1/2:ℝ)) a P hP
    have hc : 0<pekarGaussianNormalization/(2*α^3) :=
      div_pos pekarGaussianNormalization_pos (mul_pos (by norm_num) (pow_pos hαpos 3))
    have hU : Function.Injective U := trialMap_injective_of_norm_sq_lower_bound U hc
      (fun v => (hn v).2.1)
    have hS : Function.Injective S := fun v w hv => hU (congrArg Subtype.val hv)
    refine ⟨hn,hS,?_⟩
    exact (LinearMap.finrank_range_of_inj hS).trans (pekarTrialCoefficientSpace_finrank n)

end Spatial
