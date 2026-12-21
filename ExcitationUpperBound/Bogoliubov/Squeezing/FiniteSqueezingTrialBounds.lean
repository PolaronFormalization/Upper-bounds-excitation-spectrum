import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrialMoments
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingDamping

/-! Uniform number-form bounds and damping preimages for every vector in
the actual finite squeezed trial space. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M q : ℕ}

theorem finiteOccupationTrialMap_eq_core
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (c : Fin q → ℂ) :
    finiteOccupationTrialMap b x c =
      finiteParticleNumberFormGraph (finiteOccupationCoreMap b x c) := by
  have he : numberDomainEmbedding (1/2) (by norm_num) (finiteOccupationTrialMap b x c) =
      numberDomainEmbedding (1/2) (by norm_num)
        (finiteParticleNumberFormGraph (finiteOccupationCoreMap b x c)) := by
    rw [finiteOccupationTrialMap_embedding, finiteParticleNumberFormGraph_embedding,
      finiteOccupationCoreMap_value]
  apply Subtype.ext
  exact (numberDomainEmbedding_apply (1/2) (by norm_num) _).symm.trans
    (he.trans (numberDomainEmbedding_apply (1/2) (by norm_num) _))

/-- A uniform number-half graph constant, independent of the selected
one-particle modes and their number. -/
def finiteSqueezedTrialNumberHalfConstant (β T : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (Real.exp (T / β) * ((m : ℝ) + 1))

theorem finiteSqueezedTrialNumberHalfConstant_nonneg (β T : ℝ) (m : ℕ) :
    0 ≤ finiteSqueezedTrialNumberHalfConstant β T m := Real.sqrt_nonneg _

theorem finiteSqueezedTrialMap_numberHalf_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T : ℝ} (hβ : 0 < β)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1 - d i) (htrace : ∑ i, d i ≤ T)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (m : ℕ) (hm : ∀ i, (x i).sum (fun _ k => k) ≤ m) (c : Fin q → ℂ) :
    ‖finiteSqueezedTrialMap b d hd1 x c‖ ≤
      finiteSqueezedTrialNumberHalfConstant β T m *
        ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c)‖ := by
  have h := finiteSqueezing_number_graph_bound b d hd1 hβ hd hgap htrace
    (finiteOccupationTrialMap b x c)
  change ‖finiteSqueezedTrialMap b d hd1 x c‖ ^ 2 ≤
    Real.exp (T / β) * ‖finiteOccupationTrialMap b x c‖ ^ 2 at h
  have hcore := finiteParticleNumberFormGraph_norm_le m (finiteOccupationCoreMap b x c)
    (finiteOccupationCoreMap_support b x m hm c)
  rw [← finiteOccupationTrialMap_eq_core] at hcore
  have hcoresq := mul_self_le_mul_self (norm_nonneg _) hcore
  have hsqrt := Real.sq_sqrt (show 0 ≤ (m : ℝ) + 1 by positivity)
  have hs : ‖finiteOccupationTrialMap b x c‖ ^ 2 ≤
      ((m : ℝ) + 1) * ‖(finiteOccupationCoreMap b x c).val‖ ^ 2 := by
    nlinarith only [hcoresq, hsqrt]
  have htotal := h.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  rw [finiteSqueezedTrialMap_core_value, LinearIsometryEquiv.norm_map]
  unfold finiteSqueezedTrialNumberHalfConstant
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact htotal.trans_eq (by ring)

/-- Concrete exponential-number preimages for the entire coefficient span. -/
theorem finiteSqueezedTrialMap_exists_damping_preimage
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T : ℝ} (hβ : 0 < β)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1 - d i) (htrace : ∑ i, d i ≤ T)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (m : ℕ) (hm : ∀ i, (x i).sum (fun _ k => k) ≤ m) (c : Fin q → ℂ) :
    ∃ z : Spatial.Bosons.BosonicFockSpace,
      numberDamping (Real.exp (-finiteSqueezingExponentialRadius β T m))
        (exponentialDamping_parameter
          (finiteSqueezingExponentialRadius_pos hβ
            ((Finset.sum_nonneg (fun i _ => hd i)).trans htrace) m).le) z =
        numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c) ∧
      ‖z‖ ≤ 2 * ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x c)‖ := by
  rw [finiteSqueezedTrialMap_core_value]
  exact finiteSqueezing_exists_damping_preimage b d hd1 hβ hd hgap htrace m
    (finiteOccupationCoreMap b x c) (finiteOccupationCoreMap_support b x m hm c)

end Spatial.Bosons
