import ExcitationUpperBound.Trial.Gram.SelectedCorrectedGram
import ExcitationUpperBound.Fock.Number.NumberDampedNumber

/-! Original number insertions on the concrete selected Pekar trials.
All graph, vacuum and global localization assertions are proved for the
literal physical vectors, uniformly in the cutoff and finite vacuum tail. -/

noncomputable section
set_option maxHeartbeats 400000

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

def pekarTrialNumberDamping (n : ℕ) : ℝ :=
  finiteSqueezingFieldDamping pekarTrialSqueezingGap pekarResponseTraceBound (pekarTrialParticleBound n)

theorem pekarTrialNumberDamping_pos (n : ℕ) : 0<pekarTrialNumberDamping n :=
  finiteSqueezingFieldDamping_pos _ _ _

theorem pekarTrialNumberDamping_lt_one (n : ℕ) : pekarTrialNumberDamping n<1 :=
  finiteSqueezingFieldDamping_lt_one pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg _

namespace Analysis.PekarCutoffTrialSelection

variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

theorem physicalVector_damping_preimage (v : Fin (n+1) → ℂ) :
    ∃ z : Spatial.Bosons.BosonicFockSpace,
      a.physicalVector v = numberDamping (pekarTrialNumberDamping n*pekarTrialNumberDamping n)
        (by rw [abs_mul,abs_of_pos (pekarTrialNumberDamping_pos n)]
            nlinarith [pekarTrialNumberDamping_pos n,pekarTrialNumberDamping_lt_one n]) z ∧
      ‖z‖≤2*‖a.physicalVector v‖ := by
  obtain ⟨z,hz,hn⟩ := finiteSqueezedTrialMap_exists_damping_preimage a.basis a.weight
    a.weight_lt_one pekarTrialSqueezingGap_pos a.weight_nonneg a.weight_gap a.weight_trace
    a.occupation (pekarTrialParticleBound n) a.occupation_number v
  refine ⟨z,?_,hn⟩
  simpa only [pekarTrialNumberDamping,finiteSqueezingFieldDamping_square,physicalVector,trialMap] using hz.symm

theorem numberTrialMap_embedding (v : Fin (n+1) → ℂ) :
    numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=a.physicalVector v :=
  finiteSqueezedNumberTrialMap_embedding a.basis a.weight a.weight_lt_one a.occupation v

theorem trialMap_vacuum (v : Fin (n+1) → ℂ) : HasVacuumComplement a.basis (a.trialMap v) :=
  finiteSqueezedTrialMap_vacuum_complement a.basis a.weight a.weight_lt_one a.occupation
    a.occupation_vacuum v

/-- The true NΓ has a uniformly bounded preimage under a fixed strict damping. -/
theorem numberAction_damping_preimage (v : Fin (n+1) → ℂ) :
    ∃ z : Spatial.Bosons.BosonicFockSpace,
      numberDamping (pekarTrialNumberDamping n)
        (by rw [abs_of_pos (pekarTrialNumberDamping_pos n)]
            exact (pekarTrialNumberDamping_lt_one n).le) z = numberDomainNumber (a.numberTrialMap v) ∧
      ‖z‖≤(2*numberDampingHalfConstant (pekarTrialNumberDamping n))*‖a.physicalVector v‖ := by
  obtain ⟨z,hz,hn⟩ := a.physicalVector_damping_preimage v
  refine ⟨numberDampingNumberMap _ (pekarTrialNumberDamping_pos n).le
    (pekarTrialNumberDamping_lt_one n) z,?_,?_⟩
  · apply numberDampedNumberPreimage_identity _ (pekarTrialNumberDamping_pos n)
    rw [a.numberTrialMap_embedding]
    exact hz
  · exact (numberDampingNumberMap_norm _ (pekarTrialNumberDamping_pos n).le
      (pekarTrialNumberDamping_lt_one n) z).trans
      ((mul_le_mul_of_nonneg_left hn (numberDampingHalfConstant_nonneg _)).trans_eq (by ring))

/-- The true NΓ belongs to the original number-half graph and remains
vacuum in the entire complementary one-particle space. -/
theorem numberAction_exists_form (v : Fin (n+1) → ℂ) :
    ∃ u : PhononNumberFormGraph,
      numberDomainEmbedding (1/2) (by norm_num) u=numberDomainNumber (a.numberTrialMap v) ∧
      HasVacuumComplement a.basis u ∧
      ‖u‖≤(2*numberDampingHalfConstant (pekarTrialNumberDamping n)^2)*‖a.physicalVector v‖ := by
  obtain ⟨z,hz,hn⟩ := a.physicalVector_damping_preimage v
  let u := numberDampedNumberHalf _ (pekarTrialNumberDamping_pos n).le
    (pekarTrialNumberDamping_lt_one n) z
  have he : numberDomainEmbedding (1/2) (by norm_num) u=numberDomainNumber (a.numberTrialMap v) := by
    apply numberDampedNumberHalf_identity _ (pekarTrialNumberDamping_pos n)
    rw [a.numberTrialMap_embedding]
    exact hz
  refine ⟨u,he,?_,?_⟩
  · apply (a.trialMap_vacuum v).number_action a.basis (a.trialMap v) u
    intro k
    rw [he,numberDomainNumber_sector,a.numberTrialMap_embedding]
    rfl
  · exact (numberDampedNumberHalf_norm _ (pekarTrialNumberDamping_pos n).le
      (pekarTrialNumberDamping_lt_one n) z).trans
      ((mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq (by ring))

theorem numberAction_norm (v : Fin (n+1) → ℂ) :
    ‖numberDomainNumber (a.numberTrialMap v)‖≤
      (2*numberDampingHalfConstant (pekarTrialNumberDamping n))*‖a.physicalVector v‖ := by
  obtain ⟨z,hz,hn⟩ := a.numberAction_damping_preimage v
  rw [← hz]
  exact (numberDamping_norm_apply_le _ _ z).trans hn

end Analysis.PekarCutoffTrialSelection

/-- Uniform global Gaussian localization after the literal N insertion. -/
theorem pekarSelectedTrial_number_gaussian_bound {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (L ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v w : Fin (n+1) → ℂ) (α : ℝ) (P y z : Spatial.EuclideanSpace3),
      ‖⟪numberDomainNumber (a.numberTrialMap v),fockTranslation b₀ z
        (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector w))⟫_ℂ‖ ≤
      (4*numberDampingHalfConstant (pekarTrialNumberDamping n))*
        Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖*‖a.physicalVector w‖ := by
  let r := pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  have hr : |r|<1 := by rw [abs_of_pos hr0]; exact hr1
  obtain ⟨c,hc,h⟩ := pekarRelativeWeyl_translated_gaussian_bound b₀ r hr
  refine ⟨c,hc,?_⟩
  intro L ε η a v w α P y z
  obtain ⟨zv,hzv,hnv⟩ := a.numberAction_damping_preimage v
  obtain ⟨zw,hzw,hnw⟩ := a.physicalVector_damping_preimage w
  have hw : a.physicalVector w=numberDamping r hr.le (numberDamping r hr.le zw) := by
    rw [numberDamping_mul]
    exact hzw
  rw [← hzv,hw]
  apply (h α P y z zv (numberDamping r hr.le zw)).trans
  have hvn := mul_le_mul_of_nonneg_left hnv (Real.exp_pos (-c*α^2*min (‖y‖^2) 1)).le
  have hwn := (numberDamping_norm_apply_le r hr.le zw).trans hnw
  apply (mul_le_mul hvn hwn (norm_nonneg _) (by positivity [numberDampingHalfConstant_nonneg r])).trans_eq
  rw [← hw]
  ring

end Spatial
