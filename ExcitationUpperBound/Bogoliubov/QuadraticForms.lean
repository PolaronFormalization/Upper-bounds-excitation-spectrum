import ExcitationUpperBound.Fock.Number.NumberQuadraticVariational
import ExcitationUpperBound.Pekar.Hessian.HessianTrace

/-! The blueprint's quadratic form for L=K−Π, on the original Fock number domain. -/
noncomputable section
open Filter
open Spatial.Bosons
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

/-- L has zero translation weights and the positive internal response eigenvalues. -/
def pekarQuadraticFieldWeight : Fin 3 ⊕ ℕ → ℝ :=
  Sum.elim (fun _ => 0) internalResponseEigenvalue

def pekarQuadraticTrace : ℝ := ∑' n, internalResponseEigenvalue n

lemma pekarQuadraticFieldWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ pekarQuadraticFieldWeight i := by
  cases i with
  | inl j => exact le_rfl
  | inr n => exact (internalResponseEigenvalue_pos n).le

lemma pekarQuadraticFieldWeight_le (i : Fin 3 ⊕ ℕ) :
    pekarQuadraticFieldWeight i ≤ internalResponseEigenvalue 0 := by
  cases i with
  | inl j => exact (internalResponseEigenvalue_pos 0).le
  | inr n => exact internalResponseEigenvalue_antitone (Nat.zero_le n)

/-- The trace omits exactly the three translation directions, with no change of normalization. -/
theorem pekarQuadraticFieldWeight_hasSum : HasSum pekarQuadraticFieldWeight pekarQuadraticTrace := by
  have h0 : HasSum (pekarQuadraticFieldWeight ∘ Sum.inl) (0 : ℝ) := hasSum_zero
  have hk : HasSum (pekarQuadraticFieldWeight ∘ Sum.inr) pekarQuadraticTrace :=
    internalResponseEigenvalue_summable.hasSum
  simpa only [zero_add] using h0.sum hk

lemma pekarQuadraticFieldWeight_summable : Summable pekarQuadraticFieldWeight :=
  pekarQuadraticFieldWeight_hasSum.summable

lemma pekarQuadraticFieldWeight_tsum : (∑' i, pekarQuadraticFieldWeight i) = pekarQuadraticTrace :=
  pekarQuadraticFieldWeight_hasSum.tsum_eq

/-- The source b₀ uses the original unscaled number and actual field maps. -/
def pekarQuadraticEnergy (u : PhononNumberFormGraph) : ℝ :=
  numberQuadraticEnergy pekarHessianComplexBasis pekarQuadraticFieldWeight u

/-- The first M internal modes; residual translation and higher modes are not discarded. -/
def pekarQuadraticCutoff (M : ℕ) : Finset (Fin 3 ⊕ ℕ) := (Finset.range M).image Sum.inr

def pekarQuadraticTail (M : ℕ) : ℝ := fieldTraceTail pekarQuadraticFieldWeight (pekarQuadraticCutoff M)

def pekarTruncatedQuadraticEnergy (M : ℕ) (u : PhononNumberFormGraph) : ℝ :=
  truncatedNumberQuadraticEnergy pekarHessianComplexBasis pekarQuadraticFieldWeight (pekarQuadraticCutoff M) u

/-- Exact trace-tail formula with the zero-based Lean indexing of the positive modes. -/
theorem pekarQuadraticTail_eq (M : ℕ) :
    pekarQuadraticTail M = pekarQuadraticTrace - ∑ n ∈ Finset.range M, internalResponseEigenvalue n := by
  rw [pekarQuadraticTail, fieldTraceTail_eq _ pekarQuadraticFieldWeight_summable,
    pekarQuadraticFieldWeight_tsum, pekarQuadraticCutoff, Finset.sum_image]
  · rfl
  · intro i _ j _ h
    exact Sum.inr.inj h

lemma pekarQuadraticTail_nonneg (M : ℕ) : 0 ≤ pekarQuadraticTail M :=
  fieldTraceTail_nonneg _ pekarQuadraticFieldWeight_nonneg _

/-- Summability of the response eigenvalues supplies the vanishing tail required by minmax convergence. -/
theorem pekarQuadraticTail_tendsto_zero : Tendsto pekarQuadraticTail atTop (nhds 0) := by
  have hp : Tendsto (fun M => ∑ n ∈ Finset.range M, internalResponseEigenvalue n)
      atTop (nhds pekarQuadraticTrace) := internalResponseEigenvalue_summable.hasSum.tendsto_sum_nat
  have he : pekarQuadraticTail =
      (fun M => pekarQuadraticTrace - ∑ n ∈ Finset.range M, internalResponseEigenvalue n) :=
    funext pekarQuadraticTail_eq
  rw [he]
  have hc : Tendsto (fun _ : ℕ => pekarQuadraticTrace) atTop (nhds pekarQuadraticTrace) :=
    tendsto_const_nhds
  simpa only [sub_self] using hc.sub hp

/-- The source's explicit spectral-gap coercivity, not an assumed lower bound. -/
theorem pekarQuadraticEnergy_lower (u : PhononNumberFormGraph) :
    internalHessianFrequency ^ 2 * ‖numberHalfMap u‖ ^ 2 -
      (1/2 : ℝ) * pekarQuadraticTrace * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 ≤
      pekarQuadraticEnergy u := by
  have h := numberQuadraticEnergy_lower pekarHessianComplexBasis pekarQuadraticFieldWeight
    pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le pekarQuadraticFieldWeight_le u
  simpa only [pekarQuadraticEnergy, internalHessianFrequency,
    Real.sq_sqrt (sub_pos.mpr (internalResponseEigenvalue_lt_one 0)).le,
    pekarQuadraticFieldWeight_tsum] using h

/-- All closedness hypotheses follow from the response eigenvalues. -/
def pekarQuadraticClosedData : Spatial.Operators.CoerciveFormData PhononNumberFormGraph Spatial.Bosons.BosonicFockSpace :=
  numberQuadraticCoerciveData pekarHessianComplexBasis pekarQuadraticFieldWeight
    pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) pekarQuadraticFieldWeight_le

theorem pekarQuadraticEnergySpace_complete : CompleteSpace (Spatial.Operators.EnergySpace pekarQuadraticClosedData) :=
  inferInstance

theorem pekarQuadraticCompletedEnergy_domain :
    Set.range (Spatial.Operators.completedEnergyEmbedding pekarQuadraticClosedData) =
      ((Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain : Set Spatial.Bosons.BosonicFockSpace) :=
  numberQuadraticCompletedEnergy_domain pekarHessianComplexBasis pekarQuadraticFieldWeight
    pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) pekarQuadraticFieldWeight_le

/-- The finite quadratic forms satisfy the source order on the common domain. -/
theorem pekarQuadraticEnergy_order (M : ℕ) (u : PhononNumberFormGraph) :
    pekarQuadraticEnergy u ≤ pekarTruncatedQuadraticEnergy M u ∧
      pekarTruncatedQuadraticEnergy M u ≤ ‖numberHalfMap u‖ ^ 2 :=
  numberQuadraticEnergy_order pekarHessianComplexBasis pekarQuadraticFieldWeight
    pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable (pekarQuadraticCutoff M) u

/-- The actual trace-tail estimate, with no extra spectral or domain assumption. -/
theorem pekarQuadraticEnergy_tail (M : ℕ) (u : PhononNumberFormGraph) :
    0 ≤ pekarTruncatedQuadraticEnergy M u - pekarQuadraticEnergy u ∧
      pekarTruncatedQuadraticEnergy M u - pekarQuadraticEnergy u ≤ pekarQuadraticTail M *
        (‖numberHalfMap u‖ ^ 2 + ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2) :=
  numberQuadraticEnergy_tail pekarHessianComplexBasis pekarQuadraticFieldWeight
    pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable (pekarQuadraticCutoff M) u

/-- Finite cutoffs have complete form graphs on the very same original domain. -/
def pekarTruncatedQuadraticClosedData (M : ℕ) :
    Spatial.Operators.CoerciveFormData PhononNumberFormGraph Spatial.Bosons.BosonicFockSpace :=
  numberQuadraticCoerciveData pekarHessianComplexBasis
    (fieldWeightCutoff pekarQuadraticFieldWeight (pekarQuadraticCutoff M))
    (fieldWeightCutoff_nonneg _ pekarQuadraticFieldWeight_nonneg _)
    (fieldWeightCutoff_summable _ pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable _)
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0)
    (fun i => (fieldWeightCutoff_le _ pekarQuadraticFieldWeight_nonneg _ i).trans (pekarQuadraticFieldWeight_le i))

theorem pekarTruncatedQuadraticEnergySpace_complete (M : ℕ) :
    CompleteSpace (Spatial.Operators.EnergySpace (pekarTruncatedQuadraticClosedData M)) := inferInstance

theorem pekarTruncatedQuadraticCompletedEnergy_domain (M : ℕ) :
    Set.range (Spatial.Operators.completedEnergyEmbedding (pekarTruncatedQuadraticClosedData M)) =
      ((Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain : Set Spatial.Bosons.BosonicFockSpace) :=
  numberQuadraticCompletedEnergy_domain pekarHessianComplexBasis
    (fieldWeightCutoff pekarQuadraticFieldWeight (pekarQuadraticCutoff M))
    (fieldWeightCutoff_nonneg _ pekarQuadraticFieldWeight_nonneg _)
    (fieldWeightCutoff_summable _ pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable _)
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0)
    (fun i => (fieldWeightCutoff_le _ pekarQuadraticFieldWeight_nonneg _ i).trans (pekarQuadraticFieldWeight_le i))

/-- Its energy is the literal finite field sum used in the source b_M. -/
theorem pekarTruncatedQuadraticClosedData_energy (M : ℕ) (u : PhononNumberFormGraph) :
    ((pekarTruncatedQuadraticClosedData M).form u u).re = pekarTruncatedQuadraticEnergy M u := by
  change (numberQuadraticPairing pekarHessianComplexBasis
    (fieldWeightCutoff pekarQuadraticFieldWeight (pekarQuadraticCutoff M)) u u).re = _
  rw [numberQuadraticPairing_self pekarHessianComplexBasis _
    (fieldWeightCutoff_nonneg _ pekarQuadraticFieldWeight_nonneg _)
    (fieldWeightCutoff_summable _ pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable _),
    Complex.ofReal_re]
  unfold numberQuadraticEnergy pekarTruncatedQuadraticEnergy truncatedNumberQuadraticEnergy
  rw [weightedFieldEnergy_cutoff _ _ pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable]

/-- The actual source quadratic form on Nhalf with the inherited ambient Fock norm. -/
def pekarQuadraticForm : Spatial.Operators.AlgebraicForm (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain :=
  numberDomainQuadraticForm pekarHessianComplexBasis pekarQuadraticFieldWeight

def pekarTruncatedQuadraticForm (M : ℕ) : Spatial.Operators.AlgebraicForm (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain :=
  truncatedNumberDomainQuadraticForm pekarHessianComplexBasis pekarQuadraticFieldWeight (pekarQuadraticCutoff M)

/-- Exact source minmax inequalities, using the proved actual ω and trace. -/
theorem pekarQuadratic_minmax_bounds (M n : ℕ) (hn : 0 < n) :
    SpatialVariational.minmaxValue pekarQuadraticForm n ≤ SpatialVariational.minmaxValue (pekarTruncatedQuadraticForm M) n ∧
    SpatialVariational.minmaxValue (pekarTruncatedQuadraticForm M) n ≤
      (1 + pekarQuadraticTail M / internalHessianFrequency ^ 2) *
        SpatialVariational.minmaxValue pekarQuadraticForm n +
      pekarQuadraticTail M * (1 + pekarQuadraticTrace / (2 * internalHessianFrequency ^ 2)) := by
  have h := numberDomainQuadraticForm_minmax_bounds pekarHessianComplexBasis (Sum.inr 0)
    pekarQuadraticFieldWeight pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable
    (pekarQuadraticCutoff M) (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) pekarQuadraticFieldWeight_le n hn
  simpa only [pekarQuadraticForm, pekarTruncatedQuadraticForm, pekarQuadraticTail,
    internalHessianFrequency, Real.sq_sqrt (sub_pos.mpr (internalResponseEigenvalue_lt_one 0)).le,
    pekarQuadraticFieldWeight_tsum] using h

/-- The source's actual quadratic minmax convergence, for every one-based index. -/
theorem pekarQuadratic_minmax_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun M => SpatialVariational.minmaxValue (pekarTruncatedQuadraticForm M) n) atTop
      (nhds (SpatialVariational.minmaxValue pekarQuadraticForm n)) :=
  numberDomainQuadraticForm_minmax_tendsto pekarHessianComplexBasis (Sum.inr 0)
    pekarQuadraticFieldWeight pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) pekarQuadraticFieldWeight_le
    pekarQuadraticCutoff pekarQuadraticTail_tendsto_zero n hn

/-- Identification with the precise original-operator definition of b₀. -/
theorem pekarQuadraticForm_energy_eq_series (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy pekarQuadraticForm u = ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑' i, pekarQuadraticFieldWeight i * ‖Spatial.Bosons.ordinaryField (pekarHessianComplexBasis i) u‖ ^ 2 :=
  numberDomainQuadraticForm_energy_eq_series _ _ pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable u

/-- Identification with the precise finite original-operator definition of b_M. -/
theorem pekarTruncatedQuadraticForm_energy_eq_sum (M : ℕ) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (pekarTruncatedQuadraticForm M) u = ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑ i ∈ pekarQuadraticCutoff M,
        pekarQuadraticFieldWeight i * ‖Spatial.Bosons.ordinaryField (pekarHessianComplexBasis i) u‖ ^ 2 :=
  truncatedNumberDomainQuadraticForm_energy_eq_sum _ _ pekarQuadraticFieldWeight_nonneg
    pekarQuadraticFieldWeight_summable _ u

/-- The graph and ambient-domain energies represent the exact same physical vector. -/
theorem pekarQuadraticForm_energy (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy pekarQuadraticForm u = pekarQuadraticEnergy (numberFormDomainGraphMap u) :=
  numberDomainQuadraticForm_energy _ _ pekarQuadraticFieldWeight_nonneg pekarQuadraticFieldWeight_summable u

theorem pekarTruncatedQuadraticForm_energy (M : ℕ) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (pekarTruncatedQuadraticForm M) u =
      pekarTruncatedQuadraticEnergy M (numberFormDomainGraphMap u) :=
  truncatedNumberDomainQuadraticForm_energy _ _ pekarQuadraticFieldWeight_nonneg
    pekarQuadraticFieldWeight_summable _ u

/-- The source coercivity inequality in the original unscaled number operator. -/
theorem pekarQuadraticForm_coercive (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    internalHessianFrequency ^ 2 * ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 -
      (1/2 : ℝ) * pekarQuadraticTrace * ‖u.val‖ ^ 2 ≤ SpatialVariational.energy pekarQuadraticForm u := by
  rw [pekarQuadraticForm_energy]
  have h := pekarQuadraticEnergy_lower (numberFormDomainGraphMap u)
  rw [numberFormDomainGraphMap_number, numberFormDomainGraphMap_embedding] at h
  exact h

/-- The complete source order in the original ambient-norm form domain. -/
theorem pekarQuadraticForm_order (M : ℕ) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy pekarQuadraticForm u ≤ SpatialVariational.energy (pekarTruncatedQuadraticForm M) u ∧
      SpatialVariational.energy (pekarTruncatedQuadraticForm M) u ≤ ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 := by
  rw [pekarQuadraticForm_energy, pekarTruncatedQuadraticForm_energy]
  have h := pekarQuadraticEnergy_order M (numberFormDomainGraphMap u)
  rw [numberFormDomainGraphMap_number] at h
  exact h

/-- The source trace-tail estimate on the original physical vector, with the exact stated constants. -/
theorem pekarQuadraticForm_tail (M : ℕ) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    0 ≤ SpatialVariational.energy (pekarTruncatedQuadraticForm M) u - SpatialVariational.energy pekarQuadraticForm u ∧
      SpatialVariational.energy (pekarTruncatedQuadraticForm M) u - SpatialVariational.energy pekarQuadraticForm u ≤
        pekarQuadraticTail M * (‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 + ‖u.val‖ ^ 2) := by
  rw [pekarQuadraticForm_energy, pekarTruncatedQuadraticForm_energy]
  have h := pekarQuadraticEnergy_tail M (numberFormDomainGraphMap u)
  rw [numberFormDomainGraphMap_number, numberFormDomainGraphMap_embedding] at h
  exact h

end Spatial.Analysis
