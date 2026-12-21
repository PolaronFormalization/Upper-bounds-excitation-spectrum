import ExcitationUpperBound.Variational.MatchedTrialSpace
import ExcitationUpperBound.Variational.GaussianRayleighAssembly

/-! Min–max argument for the parabolic upper bound.
The concrete trial spaces and all their norm and effective-energy bounds
are supplied by `exists_matched_trial_space`. The helper below isolates
the corrected numerator estimate, which follows from the product, mixed
and correction terms in the trial energy. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
namespace Spatial
open Analysis Bosons

/-- The purely parabolic effective energy, in the normalization of the
original strong-coupling fiber form. -/
def parabolicEnergy (n : ℕ) (α : ℝ) (P : Spatial.EuclideanSpace3) : ℝ :=
  pekarMassEnergy 1+α^(-2:ℝ)*(pekarBogoliubovCorrection+pekarOccupationLevel n)+
    ‖P‖^2/(2*α^4*landauPekarMass)

/-- All parameter choices, finite squeezing selections, Gram absorption,
and the original form min–max principle are discharged here. The sole
hypothesis is the actual corrected physical numerator estimate. -/
theorem minMax_upper_bound_of_correctedNumerator {I J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (n : ℕ)
    {ε : ℝ} (hε : 0<ε)
    (hnumerator : ∃ E : ℝ, 0≤E ∧ ∃ A₁ : ℝ, 1≤A₁ ∧
      ∀ (α : ℝ) (hα : 1≤α), A₁≤α →
      ∀ (εfrequency : ℝ), 0≤εfrequency →
      ∀ (a : PekarCutoffTrialSelection n α εfrequency (α^(-1/2:ℝ)))
      (P : Spatial.EuclideanSpace3), ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ∀ c : Fin (n+1) → ℂ,
      let S := a.correctedTrialMap b₀ bF α P α (zero_lt_one.trans_le hα) (zero_lt_one.trans_le hα)
      SpatialVariational.energy (fiberHamiltonianForm b₀ α hα P) (S c)-
        (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖(S c).val‖^2≤
      (pekarGaussianNormalization/α^3)*α^(-2:ℝ)*
        (numberQuadraticEnergy (pekarCutoffComplexBasis α) (pekarCutoffResponseWeight α)
          (a.trialMap c)-(3/2)*‖a.physicalVector c‖^2)+
      E*α^(-11/2+parabolicErrorExponent ε)*‖a.physicalVector c‖^2) :
    ∃ C : ℝ, 0≤C ∧ ∃ A : ℝ, 1≤A ∧
      ∀ (α : ℝ) (hα : 1≤α), A≤α → ∀ P : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      SpatialVariational.minmaxValue (fiberHamiltonianForm b₀ α hα P) (n+1)≤
        parabolicEnergy n α P+C*α^(-5/2+ε) := by
  obtain ⟨hσ,hσε,hσquarter⟩ := parabolicErrorExponent_bounds hε
  let p := 1-parabolicErrorExponent ε
  have hp : 0<p := by dsimp [p]; linarith
  have hp1 : p<1 := by dsimp [p]; linarith
  have hpε : (1-p)/2≤ε := by dsimp [p]; linarith
  obtain ⟨C,hC,D,hD,A₀,hA₀,htrial⟩ := exists_matched_trial_space (I := I) b₀ n hp hp1
  obtain ⟨E,hE,A₁,hA₁,hnumerator⟩ := hnumerator
  let target := pekarBogoliubovCorrection+pekarOccupationLevel n
  let K := |target| * D+pekarGaussianNormalization*C+E
  have hK : 0≤K := add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg target) hD) (mul_nonneg pekarGaussianNormalization_pos.le hC)) hE
  refine ⟨(2/pekarGaussianNormalization)*K,
    mul_nonneg (div_nonneg (by norm_num) pekarGaussianNormalization_pos.le) hK,
    max A₀ A₁,hA₀.trans (le_max_left _ _),?_⟩
  intro α hα hlarge P hP
  have hαpos := zero_lt_one.trans_le hα
  obtain ⟨εfrequency,hfrequency,a,heffective,hspace⟩ :=
    htrial α hα ((le_max_left _ _).trans hlarge)
  obtain ⟨hnorm,_,_⟩ := hspace bF P hP
  let S := a.euclideanTrialMap b₀ bF α P α hαpos hαpos
  let base := pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass)
  have hSenergy (v : PekarTrialCoefficientSpace n) :
      SpatialVariational.energy (fiberHamiltonianForm b₀ α hα P) (S v)≤
        (base+α^(-2:ℝ)*target)*‖(S v).val‖^2+
          (K*α^(-11/2+ε))*‖v‖^2 := by
    have hnum := hnumerator α hα ((le_max_right _ _).trans hlarge)
      εfrequency hfrequency a P hP (pekarTrialCoefficientValues n v)
    change SpatialVariational.energy (fiberHamiltonianForm b₀ α hα P) (S v)-base*‖(S v).val‖^2≤
      (pekarGaussianNormalization/α^3)*α^(-2:ℝ)*
        (numberQuadraticEnergy (pekarCutoffComplexBasis α) (pekarCutoffResponseWeight α)
          (a.trialMap (pekarTrialCoefficientValues n v))-(3/2)*‖a.squeezedCoefficientIsometry v‖^2)+
      E*α^(-11/2+parabolicErrorExponent ε)*‖a.squeezedCoefficientIsometry v‖^2 at hnum
    rw [LinearIsometry.norm_map] at hnum
    have hcenter := centeredEnergy_le_of_referenceNorm
      (div_nonneg pekarGaussianNormalization_pos.le (pow_nonneg hαpos.le 3))
      (Real.rpow_nonneg hαpos.le (-2)) (hnorm v).1 (heffective v) hnum
    have hpower := matchedGaussianNumeratorRemainder_bound (target := target) hα
      pekarGaussianNormalization_pos.le hC hD hE hε.le hpε hσε
    have hscaled := mul_le_mul_of_nonneg_right hpower (sq_nonneg ‖v‖)
    exact hcenter.trans (by
      change (base+α^(-2:ℝ)*target)*‖(S v).val‖^2+_≤_
      linarith only [hscaled])
  have hminmax := fiberHamiltonian_minmax_le_of_trialMap_bounds b₀ α hα P n
    (pekarTrialCoefficientSpace_finrank n) S
    (div_pos pekarGaussianNormalization_pos (mul_pos (by norm_num) (pow_pos hαpos 3)))
    (mul_nonneg hK (Real.rpow_nonneg hαpos.le _))
    (fun v => (hnorm v).2.1) hSenergy
  rw [gaussianNumeratorRemainder_divide hαpos pekarGaussianNormalization_pos] at hminmax
  exact hminmax.trans_eq (by dsimp [parabolicEnergy,base,target]; ring)

end Spatial
