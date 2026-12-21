import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedTrialBounds
import ExcitationUpperBound.Fock.Number.NumberWeightedInterpolation
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezedNumberTrial
import ExcitationUpperBound.Fock.Number.NumberOperatorGraphCovariance

/-! Arbitrarily small losses in the translation estimates for the actual
selected squeezed trials, in every fixed number graph. No weighted
momentum-domain assumption is used. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
open Spatial.Bosons

/-- A fixed uniform bound for the r-th strong shifted number moment. -/
def pekarTrialNumberMomentBound (n r : ℕ) : ℝ :=
  (2*finiteSqueezingMomentConstant pekarTrialSqueezingGap pekarResponseTraceBound*
    ((pekarTrialParticleBound n : ℝ)+1))^r*(r.factorial : ℝ)

theorem pekarTrialNumberMomentBound_nonneg (n r : ℕ) : 0≤pekarTrialNumberMomentBound n r := by
  have h := finiteSqueezingMomentConstant_nonneg pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg
  unfold pekarTrialNumberMomentBound
  positivity

/-- A genuine number-domain bound for the literal physical translation
of every complex superposition in the selected trial family. -/
theorem pekarFiniteSqueezedTrial_translation_numberPower_bound
    (n : ℕ) (s : ℝ) (hs : 0≤s) (r : ℕ) (hr : 0<r) (hsr : s≤(r:ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (c : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3),
      ∃ hdom : fockTranslation b₀ y (a.physicalVector c)-a.physicalVector c∈
        (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s).domain,
      ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s
        ⟨fockTranslation b₀ y (a.physicalVector c)-a.physicalVector c,hdom⟩‖≤
        C*(Real.sqrt L*‖y‖)^(1-s/(r:ℝ))*‖a.physicalVector c‖ := by
  obtain ⟨A,hA,hambient⟩ := pekarFiniteSqueezedTrial_translation_bound n
  let B := 2*pekarTrialNumberMomentBound n r
  have hB : 0≤B := mul_nonneg (by norm_num) (pekarTrialNumberMomentBound_nonneg n r)
  refine ⟨Real.sqrt (A^2+B^2),Real.sqrt_nonneg _,fun L hL ε η a J b₀ c y => ?_⟩
  let u : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r:ℝ)).domain :=
    ⟨a.physicalVector c,a.physicalVector_mem_numberPower c r⟩
  let z : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r:ℝ)).domain :=
    ⟨fockTranslation b₀ y u.val-u.val,
      (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r:ℝ)).domain.sub_mem
        (fockTranslation_mem_numberPower b₀ y (r:ℝ) u.val u.property) u.property⟩
  have hsmall : ‖z.val‖≤A*(Real.sqrt L*‖y‖)*‖a.physicalVector c‖ :=
    (hambient L hL ε η a b₀ c y).trans_eq (by ring)
  have hlarge : ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r:ℝ) z‖≤B*‖a.physicalVector c‖ :=
    (fockTranslation_numberPower_sub_bound b₀ y (r:ℝ) u).trans
      ((mul_le_mul_of_nonneg_left (a.physicalVector_numberPower_norm_le c r)
        (by norm_num : (0:ℝ)≤2)).trans_eq (by
          change 2*(pekarTrialNumberMomentBound n r*‖a.physicalVector c‖)=
            (2*pekarTrialNumberMomentBound n r)*‖a.physicalVector c‖
          ring))
  have h := shiftedNumberPower_interpolation_bound s (r:ℝ) (Real.sqrt L*‖y‖)
    A B ‖a.physicalVector c‖ hs hsr (Nat.cast_pos.mpr hr)
    (mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg y)) hA hB (norm_nonneg _) z hsmall hlarge
  exact ⟨shiftedNumberDomain_mono hsr z.property,h⟩

/-- The bound expressed in the original complete number graph. The
embedding equality identifies any already constructed graph lift. -/
theorem pekarFiniteSqueezedTrial_translation_weighted_bound
    (n : ℕ) (s : ℝ) (hs : 0≤s) (r : ℕ) (hr : 0<r) (hsr : s≤(r:ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (c : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3)
      (z : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector s hs),
      numberDomainEmbedding s hs z=fockTranslation b₀ y (a.physicalVector c)-a.physicalVector c →
      ‖z‖≤C*(Real.sqrt L*‖y‖)^(1-s/(r:ℝ))*‖a.physicalVector c‖ := by
  obtain ⟨C,hC,h⟩ := pekarFiniteSqueezedTrial_translation_numberPower_bound n s hs r hr hsr
  refine ⟨C,hC,fun L hL ε η a J b₀ c y z hz => ?_⟩
  obtain ⟨hdom,hbound⟩ := h L hL ε η a b₀ c y
  have he : (show (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector s).domain from z)=
      ⟨fockTranslation b₀ y (a.physicalVector c)-a.physicalVector c,hdom⟩ := by
    apply Subtype.ext
    exact (numberDomainEmbedding_apply s hs z).symm.trans hz
  rw [numberWeightedDomain_norm_eq,he]
  exact hbound

/-- Literal translation difference in the existing half-number graph. -/
theorem pekarFiniteSqueezedTrial_translation_numberHalf_bound
    (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (c : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3),
      ‖secondQuantizationNumberGraph b₀ (oneBosonTranslation y) (a.trialMap c)-a.trialMap c‖≤
        C*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector c‖ := by
  have hsr : (1/2:ℝ)≤(r:ℝ) := by
    have h : (1:ℝ)≤(r:ℝ) := by exact_mod_cast hr
    linarith
  obtain ⟨C,hC,h⟩ := pekarFiniteSqueezedTrial_translation_weighted_bound n (1/2)
    (by norm_num) r hr hsr
  refine ⟨C,hC,fun L hL ε η a J b₀ c y => h L hL ε η a b₀ c y _ ?_⟩
  rw [map_sub,secondQuantizationNumberGraph_embedding]
  rfl

/-- Literal translation difference in the existing strong number graph. -/
theorem pekarFiniteSqueezedTrial_translation_numberGraph_bound
    (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (c : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3),
      let u := finiteSqueezedNumberTrialMap a.basis a.weight a.weight_lt_one a.occupation c
      ‖secondQuantizationNumberOperatorGraph b₀ (oneBosonTranslation y) u-u‖≤
        C*(Real.sqrt L*‖y‖)^(1-1/(r:ℝ))*‖a.physicalVector c‖ := by
  have hsr : (1:ℝ)≤(r:ℝ) := by exact_mod_cast hr
  obtain ⟨C,hC,h⟩ := pekarFiniteSqueezedTrial_translation_weighted_bound n 1 zero_le_one r hr hsr
  refine ⟨C,hC,fun L hL ε η a J b₀ c y => ?_⟩
  dsimp only
  apply h L hL ε η a b₀ c y
  rw [map_sub,secondQuantizationNumberOperatorGraph_embedding,
    finiteSqueezedNumberTrialMap_embedding]
  rfl

end Spatial.Analysis
