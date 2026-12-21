import ExcitationUpperBound.Bogoliubov.QuadraticForms
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeDilationEquivalence
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual first-M Hessian modes in the verified finite squeezing coordinates. -/
noncomputable section
open Spatial.Bosons StrongCoupling.Oscillator Filter
open scoped InnerProductSpace Classical
namespace Spatial.Analysis

/-- Selected internal modes, then translation directions and shifted internal tail. -/
def pekarFiniteModeIndex (M : ℕ) : (Fin M ⊕ (Fin 3 ⊕ ℕ)) ≃ (Fin 3 ⊕ ℕ) :=
  (((Equiv.sumAssoc (Fin M) (Fin 3) ℕ).symm.trans
    ((Equiv.sumComm (Fin M) (Fin 3)).sumCongr (Equiv.refl ℕ))).trans
      (Equiv.sumAssoc (Fin 3) (Fin M) ℕ)).trans
        ((Equiv.refl (Fin 3)).sumCongr (finSumNatEquiv M))

@[simp] theorem pekarFiniteModeIndex_inl (M : ℕ) (i : Fin M) :
    pekarFiniteModeIndex M (Sum.inl i) = Sum.inr i.val := rfl

@[simp] theorem pekarFiniteModeIndex_translation (M : ℕ) (j : Fin 3) :
    pekarFiniteModeIndex M (Sum.inr (Sum.inl j)) = Sum.inl j := rfl

@[simp] theorem pekarFiniteModeIndex_tail (M n : ℕ) :
    pekarFiniteModeIndex M (Sum.inr (Sum.inr n)) = Sum.inr (M+n) := rfl

private theorem relabelCoordinates_single_one {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (i : I) :
    relabelCoordinates e (lp.single 2 i (1 : ℂ)) = (lp.single 2 (e i) (1 : ℂ) : lp (fun _ : J => ℂ) 2) := by
  apply lp.ext
  funext j
  rw [relabelCoordinates_apply]
  by_cases hj : j = e i
  · subst j
    simp
  · have hi : e.symm j ≠ i := by
      intro h
      apply hj
      simpa only [Equiv.apply_symm_apply] using congrArg e h
    simp [lp.single_apply, hj, hi]

/-- The same original one-particle basis, reindexed by existing lp unitaries. -/
def pekarFiniteModeBasis (M : ℕ) : HilbertBasis (Fin M ⊕ (Fin 3 ⊕ ℕ)) ℂ Spatial.Bosons.OneBoson :=
  HilbertBasis.ofRepr (pekarHessianComplexBasis.repr.trans (relabelCoordinates (pekarFiniteModeIndex M).symm))

theorem pekarFiniteModeBasis_apply (M : ℕ) (i : Fin M ⊕ (Fin 3 ⊕ ℕ)) :
    pekarFiniteModeBasis M i = pekarHessianComplexBasis (pekarFiniteModeIndex M i) := by
  apply (pekarFiniteModeBasis M).repr.injective
  rw [(pekarFiniteModeBasis M).repr_self]
  change lp.single 2 i (1 : ℂ) = relabelCoordinates (pekarFiniteModeIndex M).symm
    (pekarHessianComplexBasis.repr (pekarHessianComplexBasis (pekarFiniteModeIndex M i)))
  rw [pekarHessianComplexBasis.repr_self, relabelCoordinates_single_one]
  simp only [Equiv.symm_apply_apply]

@[simp] theorem pekarFiniteModeBasis_inl (M : ℕ) (i : Fin M) :
    pekarFiniteModeBasis M (Sum.inl i) = pekarHessianComplexBasis (Sum.inr i.val) := by
  rw [pekarFiniteModeBasis_apply, pekarFiniteModeIndex_inl]

def pekarFiniteModeCoupling (M : ℕ) (i : Fin M) : ℝ := internalResponseEigenvalue i.val

lemma pekarFiniteModeCoupling_lt_one (M : ℕ) (i : Fin M) : pekarFiniteModeCoupling M i < 1 :=
  internalResponseEigenvalue_lt_one i.val

/-- Exact identification of the source b_M with the already verified finite-mode form. -/
theorem pekarFiniteModeQuadraticEnergy_eq (M : ℕ) (u : PhononNumberFormGraph) :
    finiteModeQuadraticEnergy (pekarFiniteModeBasis M) (pekarFiniteModeCoupling M) u =
      pekarTruncatedQuadraticEnergy M u := by
  have hsum : (∑ j ∈ pekarQuadraticCutoff M,
      pekarQuadraticFieldWeight j * ‖ordinaryFieldHalfMap (pekarHessianComplexBasis j) u‖ ^ 2) =
      ∑ i : Fin M, pekarFiniteModeCoupling M i *
        ‖ordinaryFieldHalfMap (pekarFiniteModeBasis M (Sum.inl i)) u‖ ^ 2 := by
    unfold pekarQuadraticCutoff
    rw [Finset.sum_image]
    · change (∑ n ∈ Finset.range M, internalResponseEigenvalue n *
        ‖ordinaryFieldHalfMap (pekarHessianComplexBasis (Sum.inr n)) u‖ ^ 2) = _
      rw [Finset.sum_range (fun n => internalResponseEigenvalue n *
        ‖ordinaryFieldHalfMap (pekarHessianComplexBasis (Sum.inr n)) u‖ ^ 2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [pekarFiniteModeBasis_inl]
      rfl
    · intro i _ j _ h
      exact Sum.inr.inj h
  unfold finiteModeQuadraticEnergy pekarTruncatedQuadraticEnergy truncatedNumberQuadraticEnergy truncatedFieldEnergy
  rw [hsum]

/-- The actual finite squeezing unitary on the original Fock carrier. -/
def pekarFiniteSqueezing (M : ℕ) : Spatial.Bosons.BosonicFockSpace ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  finiteModePhysicalDilation (pekarFiniteModeBasis M) (pekarFiniteModeCoupling M) (pekarFiniteModeCoupling_lt_one M)

/-- The literal finite Bogoliubov shift, distinct from the number-graph product bound. -/
def pekarFiniteBogoliubovCorrection (M : ℕ) : ℝ :=
  (1/2 : ℝ) * (∑ i : Fin M, (Real.sqrt (1-pekarFiniteModeCoupling M i)-1))

lemma pekarFiniteBogoliubovCorrection_eq_sum (M : ℕ) :
    pekarFiniteBogoliubovCorrection M =
      (1/2 : ℝ) * (∑ n ∈ Finset.range M, (pekarInternalModeFrequency n-1)) := by
  unfold pekarFiniteBogoliubovCorrection
  rw [Finset.sum_range (fun n => pekarInternalModeFrequency n-1)]
  rfl

/-- The exact source constant, including the three translation modes' +3/2 correction. -/
theorem pekarFiniteBogoliubovCorrection_tendsto :
    Tendsto pekarFiniteBogoliubovCorrection atTop (nhds (pekarBogoliubovCorrection + 3/2)) := by
  have hp : Tendsto (fun M => ∑ n ∈ Finset.range M, (pekarInternalModeFrequency n-1)) atTop
      (nhds (∑' n, (pekarInternalModeFrequency n-1))) :=
    pekarInternalModeFrequency_shift_summable.hasSum.tendsto_sum_nat
  have he : pekarFiniteBogoliubovCorrection =
      (fun M => (1/2 : ℝ) * (∑ n ∈ Finset.range M, (pekarInternalModeFrequency n-1))) :=
    funext pekarFiniteBogoliubovCorrection_eq_sum
  have hc : (1/2 : ℝ) * (∑' n, (pekarInternalModeFrequency n-1)) = pekarBogoliubovCorrection + 3/2 := by
    have h := pekarBogoliubovCorrection_eq_series
    linarith
  rw [he]
  simpa only [hc] using hp.const_mul (1/2 : ℝ)

end Spatial.Analysis
