import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingVacuum
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTail
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeSelection

/-! The full effective energy of finite squeezed trial spaces, expressed
using the complete half-trace and the exact unsqueezed vacuum excess. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Bosons
variable {I J K : Type*} {M q : ℕ}

theorem responseFrequency_shift_norm_le {d : ℝ} (hd : 0≤d) (hd1 : d≤1) :
    ‖responseFrequency d-1‖≤d := by
  have h0 : 0≤responseFrequency d := Real.sqrt_nonneg _
  have h1 := responseFrequency_le_one hd
  have hs := responseFrequency_sq hd1
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

theorem responseFrequency_shift_summable (d : I → ℝ) (hd : ∀ i, 0≤d i)
    (hd1 : ∀ i, d i≤1) (hs : Summable d) :
    Summable (fun i => responseFrequency (d i)-1) :=
  Summable.of_norm_bounded hs (fun i => responseFrequency_shift_norm_le (hd i) (hd1 i))

def responseHalfTrace (d : I → ℝ) : ℝ := (1/2 : ℝ)*∑' i, (responseFrequency (d i)-1)

theorem weightedFieldEnergy_reindex (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (e : J ≃ I)
    (d : I → ℝ) (hd : ∀ i, 0≤d i) (hs : Summable d) (u : PhononNumberFormGraph) :
    weightedFieldEnergy (b.reindexEquivalence e) (d ∘ e) u=weightedFieldEnergy b d u := by
  have hr := (e.hasSum_iff).mpr (weightedFieldEnergy_hasSum b d hd hs u)
  have hl := weightedFieldEnergy_hasSum (b.reindexEquivalence e) (d ∘ e)
    (fun j => hd (e j)) ((e.summable_iff).mpr hs) u
  simp only [Function.comp_apply,HilbertBasis.reindexEquivalence_apply] at hl
  exact hl.unique hr

theorem numberQuadraticEnergy_reindex (b : HilbertBasis I ℂ Spatial.Bosons.OneBoson) (e : J ≃ I)
    (d : I → ℝ) (hd : ∀ i, 0≤d i) (hs : Summable d) (u : PhononNumberFormGraph) :
    numberQuadraticEnergy (b.reindexEquivalence e) (d ∘ e) u=numberQuadraticEnergy b d u := by
  unfold numberQuadraticEnergy
  rw [weightedFieldEnergy_reindex b e d hd hs]

theorem responseHalfTrace_reindex (e : J ≃ I) (d : I → ℝ) :
    responseHalfTrace (d ∘ e)=responseHalfTrace d := by
  unfold responseHalfTrace
  exact congrArg (fun r : ℝ => (1/2)*r) (e.tsum_eq (fun i => responseFrequency (d i)-1))

theorem finiteModeDiagonalWeight_full_trace
    (d : Fin M ⊕ K → ℝ) (hd : ∀ i, 0≤d i) (hd1 : ∀ i, d i≤1) (hs : Summable d)
    (p : (Fin M → ℕ) × (K →₀ ℕ)) (hp : p.2=0) :
    finiteModeDiagonalWeight (fun i => d (Sum.inl i)) p-(∑' k : K, d (Sum.inr k))/4=
      responseHalfTrace d+(∑ i, responseFrequency (d (Sum.inl i))*(p.1 i : ℝ))+
        ∑' k : K, squeezingVacuumExcess (d (Sum.inr k)) := by
  have hshift := responseFrequency_shift_summable d hd hd1 hs
  have hright := hs.comp_injective Sum.inr_injective
  have hsright := hshift.comp_injective Sum.inr_injective
  have hexcess := squeezingVacuumExcess_summable (fun k : K => d (Sum.inr k))
    (fun k => hd _) (fun k => hd1 _) hright
  have hleft : HasSum (fun k : K =>
      (responseFrequency (d (Sum.inr k))-1)/2+squeezingVacuumExcess (d (Sum.inr k)))
      (-(∑' k : K, d (Sum.inr k))/4) := by
    apply (hright.hasSum.neg.div_const 4).congr_fun
    intro k
    exact (squeezingVacuumExcess_identity (hd1 (Sum.inr k))).symm
  have htail := hleft.unique ((hsright.hasSum.div_const 2).add hexcess.hasSum)
  simp only [Function.comp_apply] at htail
  have hsplit := (hshift.comp_injective Sum.inl_injective).tsum_sum hsright
  rw [tsum_fintype (f := fun i : Fin M => responseFrequency (d (Sum.inl i))-1)] at hsplit
  unfold responseHalfTrace
  rw [hsplit]
  unfold finiteModeDiagonalWeight
  rw [hp,Finsupp.sum_zero_index]
  change (1/2 : ℝ)*(∑ i, (responseFrequency (d (Sum.inl i))-1))+
    (∑ i, responseFrequency (d (Sum.inl i))*(p.1 i : ℝ))+(0 : ℕ)-
      (∑' k : K, d (Sum.inr k))/4=_
  push_cast
  linarith

/-- An occupation upper bound and an omitted vacuum-excess bound control
the whole actual trial space with its ambient physical norm. -/
theorem finiteSqueezedTrialMap_full_energy_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M ⊕ K → ℝ)
    (hd : ∀ i, 0≤d i) (hd1 : ∀ i, d i≤1) (hs : Summable d)
    (hdsel : ∀ i, d (Sum.inl i)<1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x)
    (hvac : ∀ i, (finiteModeOccupationEquiv M K (x i)).2=0)
    {E η : ℝ}
    (hE : ∀ k, (∑ i, responseFrequency (d (Sum.inl i))*
      ((finiteModeOccupationEquiv M K (x k)).1 i : ℝ))≤E)
    (htail : (∑' k : K, squeezingVacuumExcess (d (Sum.inr k)))≤η) (c : Fin q → ℂ) :
    numberQuadraticEnergy b d (finiteSqueezedTrialMap b (fun i => d (Sum.inl i)) hdsel x c)≤
      (responseHalfTrace d+E+η)*
        ‖numberDomainEmbedding (1/2) (by norm_num)
          (finiteSqueezedTrialMap b (fun i => d (Sum.inl i)) hdsel x c)‖^2 := by
  rw [finiteSqueezedTrialMap_full_energy b d hd hs hdsel x hx hvac,
    finiteSqueezedTrialMap_norm_sq b _ hdsel x hx,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [finiteModeDiagonalWeight_full_trace d hd hd1 hs _ (hvac i)]
  linarith [hE i]

end Spatial.Bosons
