import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrials
import ExcitationUpperBound.Fock.Number.NumberQuadraticForm

/-! The unsqueezed complement stays in its actual Fock vacuum.

This gives the exact vacuum contribution of every omitted response mode,
including the scalar term that is lost if the infinite quadratic form is
silently replaced by its finite truncation.
-/

noncomputable section
open scoped BigOperators InnerProductSpace Classical
open StrongCoupling.Oscillator

namespace Spatial.Bosons

variable {K : Type*} {M q : ℕ}

/-- Every complementary mode annihilates the physical state. -/
def HasVacuumComplement (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) : Prop :=
  ∀ k, ordinaryAnnihilationHalfMap (b (Sum.inr k)) u = 0

theorem finiteModeDilation_occupation_vacuum_complement
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (x : Fin M ⊕ K →₀ ℕ)
    (hx : (finiteModeOccupationEquiv M K x).2 = 0) :
    HasVacuumComplement b (finiteModeDilationGraphMap b d hd (occupationNumberGraphVector b x)) := by
  intro k
  let u := finiteModeDilationGraphMap b d hd (occupationNumberGraphVector b x)
  have hprofile := finiteModeDilationOccupationInput_profile b d hd x
  rw [hx] at hprofile
  have hz (y : Fin M ⊕ K →₀ ℕ) :
      (y (Sum.inr k) : ℝ) *
        ‖(occupationFockHilbertBasis b).repr (numberHalfWeightedInput u).val y‖ ^ 2 = 0 := by
    by_cases hy : (finiteModeOccupationEquiv M K y).2 = 0
    · have hyk : y (Sum.inr k) = 0 := congrArg (fun m : K →₀ ℕ => m k) hy
      simp only [hyk, Nat.cast_zero, zero_mul]
    · have hc := hprofile (finiteModeOccupationEquiv M K y).1 (finiteModeOccupationEquiv M K y).2
      simp only [finiteModeCoordinateUnitary_apply, Prod.mk.eta, Equiv.symm_apply_apply,
        ite_eq_right hy, zero_mul] at hc
      change (occupationFockHilbertBasis b).repr (numberHalfWeightedInput u).val y = 0 at hc
      rw [hc, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have hn := occupation_annihilation_norm_sq b (Sum.inr k) (numberHalfWeightedInput u)
  change ‖ordinaryAnnihilationHalfMap (b (Sum.inr k)) u‖ ^ 2 = _ at hn
  simp only [hz, tsum_zero] at hn
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- Vacuum in the complement holds throughout the entire complex trial span. -/
theorem finiteSqueezedTrialMap_vacuum_complement
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (hx : ∀ i, (finiteModeOccupationEquiv M K (x i)).2 = 0) (c : Fin q → ℂ) :
    HasVacuumComplement b (finiteSqueezedTrialMap b d hd x c) := by
  intro k
  change ordinaryAnnihilationHalfMap (b (Sum.inr k))
    (finiteModeDilationGraphMap b d hd (∑ i, c i • occupationNumberGraphVector b (x i))) = 0
  simp only [map_sum, map_smul]
  have hz (i : Fin q) := finiteModeDilation_occupation_vacuum_complement b d hd (x i) (hx i) k
  simp only [hz, smul_zero, Finset.sum_const_zero]

/-- A unit complementary field has its vacuum variance, at the original field normalization. -/
theorem HasVacuumComplement.field_norm_sq
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph)
    (hu : HasVacuumComplement b u) (k : K) :
    ‖ordinaryFieldHalfMap (b (Sum.inr k)) u‖ ^ 2 =
      ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 := by
  let f := b (Sum.inr k)
  let v := numberHalfWeightedInput u
  have hA : Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f v) = 0 := hu k
  have hF := Spatial.Bosons.ordinaryField_action f v
  change ordinaryFieldHalfMap f u = _ at hF
  rw [hA, zero_add] at hF
  have hC := ordinaryCreation_norm_identity f (Spatial.Bosons.ordinaryAnnihilationRootInput f v)
    (Spatial.Bosons.ordinaryCreationRootInput f v).property
  change ‖Spatial.Bosons.ordinaryCreation f (Spatial.Bosons.ordinaryCreationRootInput f v)‖ ^ 2 =
    ‖Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f v)‖ ^ 2 +
      ‖f‖ ^ 2 * ‖v.val‖ ^ 2 at hC
  rw [hA, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    b.orthonormal.norm_eq_one (Sum.inr k), one_pow, one_mul] at hC
  exact hF ▸ hC

/-- Exact full effective energy on a state whose omitted modes are in vacuum. -/
theorem numberQuadraticEnergy_eq_finite_sub_vacuum_trace
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M ⊕ K → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hs : Summable d)
    (u : PhononNumberFormGraph) (hu : HasVacuumComplement b u) :
    numberQuadraticEnergy b d u =
      finiteModeQuadraticEnergy b (fun i => d (Sum.inl i)) u -
        ((∑' k : K, d (Sum.inr k)) / 4) *
          ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 := by
  have hsum := weightedFieldEnergy_hasSum b d hd hs u
  have hsplit := (hsum.summable.comp_injective Sum.inl_injective).tsum_sum
    (hsum.summable.comp_injective Sum.inr_injective)
  change (∑' j, d j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) = _ at hsplit
  simp_rw [hu.field_norm_sq b u] at hsplit
  rw [tsum_fintype (f := fun i : Fin M => d (Sum.inl i) *
      ‖ordinaryFieldHalfMap (b (Sum.inl i)) u‖ ^ 2), tsum_mul_right] at hsplit
  rw [hsum.tsum_eq] at hsplit
  unfold numberQuadraticEnergy finiteModeQuadraticEnergy
  rw [hsplit]
  ring

/-- Exact full response-form compression, retaining the unsqueezed vacuum trace. -/
theorem finiteSqueezedTrialMap_full_energy
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M ⊕ K → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hs : Summable d) (hd1 : ∀ i, d (Sum.inl i) < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x)
    (hvac : ∀ i, (finiteModeOccupationEquiv M K (x i)).2 = 0) (c : Fin q → ℂ) :
    numberQuadraticEnergy b d
      (finiteSqueezedTrialMap b (fun i => d (Sum.inl i)) hd1 x c) =
      ∑ i, (finiteModeDiagonalWeight (fun j => d (Sum.inl j))
          (finiteModeOccupationEquiv M K (x i)) - (∑' k : K, d (Sum.inr k)) / 4) *
        ‖c i‖ ^ 2 := by
  rw [numberQuadraticEnergy_eq_finite_sub_vacuum_trace b d hd hs _
    (finiteSqueezedTrialMap_vacuum_complement b _ hd1 x hvac c),
    finiteSqueezedTrialMap_energy b _ hd1 x hx,
    finiteSqueezedTrialMap_norm_sq b _ hd1 x hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Spatial.Bosons
