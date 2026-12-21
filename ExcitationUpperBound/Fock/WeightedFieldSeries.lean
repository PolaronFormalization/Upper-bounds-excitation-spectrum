import ExcitationUpperBound.Fock.OccupationNumberBounds
import StrongCoupling.Spatial.Fock.FieldSelfAdjointness
import StrongCoupling.Spatial.Operators.Polarization
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Summable quadratic fields on the original complete number graph. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {L : Type*}

private def fieldGraphPairing (f : Spatial.Bosons.OneBoson) : Spatial.Operators.AlgebraicForm PhononNumberFormGraph :=
  ((innerₛₗ ℂ).comp (ordinaryFieldHalfMap f).toLinearMap).compl₂ (ordinaryFieldHalfMap f).toLinearMap

private theorem fieldGraphPairing_bound (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph) :
    ‖fieldGraphPairing f u v‖ ≤ (4 * ‖f‖ ^ 2) * ‖u‖ * ‖v‖ := by
  change ‖inner ℂ (ordinaryFieldHalfMap f u) (ordinaryFieldHalfMap f v)‖ ≤ _
  calc
    _ ≤ ‖ordinaryFieldHalfMap f u‖ * ‖ordinaryFieldHalfMap f v‖ := norm_inner_le_norm _ _
    _ ≤ ((2 * ‖f‖) * ‖u‖) * ((2 * ‖f‖) * ‖v‖) := by
      exact mul_le_mul (ordinaryFieldHalfLinear_norm f u) (ordinaryFieldHalfLinear_norm f v)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The actual field Gram form on the original number graph, in the existing bounded-form space. -/
def fieldNumberGraphForm (f : Spatial.Bosons.OneBoson) : Spatial.Analysis.BoundedForm PhononNumberFormGraph :=
  Spatial.Operators.boundedAlgebraicForm (fieldGraphPairing f) (by positivity) (fieldGraphPairing_bound f)

@[simp] theorem fieldNumberGraphForm_apply (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph) :
    fieldNumberGraphForm f u v = inner ℂ (ordinaryFieldHalfMap f u) (ordinaryFieldHalfMap f v) := rfl

theorem fieldNumberGraphForm_norm_le (f : Spatial.Bosons.OneBoson) : ‖fieldNumberGraphForm f‖ ≤ 4 * ‖f‖ ^ 2 := by
  apply (Spatial.Analysis.form_norm_le_iff _ (by positivity)).mpr
  intro u v
  exact fieldGraphPairing_bound f u v

private def weightedFieldTerm (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) (j : L) :
    Spatial.Analysis.BoundedForm PhononNumberFormGraph := (t j : ℂ) • fieldNumberGraphForm (b j)

private theorem weightedFieldTerm_norm_le (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (j : L) :
    ‖weightedFieldTerm b t j‖ ≤ 4 * t j := by
  apply (Spatial.Analysis.form_norm_le_iff _ (mul_nonneg (by norm_num) (ht j))).mpr
  intro u v
  change ‖(t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht j)]
  have h : ‖inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤ 4 * ‖u‖ * ‖v‖ := by
    have hb := fieldGraphPairing_bound (b j) u v
    change ‖inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤
      (4 * ‖b j‖ ^ 2) * ‖u‖ * ‖v‖ at hb
    simpa only [b.orthonormal.norm_eq_one j, one_pow, mul_one] using hb
  calc
    _ ≤ t j * (4 * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left h (ht j)
    _ = _ := by ring

/-- Absolute convergence in bounded-form norm, using the trace-summable mode weights. -/
theorem weightedFieldForm_summable (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) :
    Summable (fun j => (t j : ℂ) • fieldNumberGraphForm (b j)) := by
  change Summable (weightedFieldTerm b t)
  exact Summable.of_norm_bounded (f := weightedFieldTerm b t)
    (g := fun j => 4 * t j) (hs.mul_left 4) (weightedFieldTerm_norm_le b t ht)

/-- The literal weighted field series, in the project's existing bounded sesquilinear-form space. -/
def weightedFieldForm (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) :
    Spatial.Analysis.BoundedForm PhononNumberFormGraph :=
  ∑' j, weightedFieldTerm b t j

/-- The uniform graph-form bound; the sharper number/trace bound is proved separately. -/
theorem weightedFieldForm_norm_le (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) :
    ‖weightedFieldForm b t‖ ≤ 4 * ∑' j, t j :=
  tsum_of_norm_bounded (f := weightedFieldTerm b t) (g := fun j => 4 * t j)
    (hs.hasSum.mul_left 4) (weightedFieldTerm_norm_le b t ht)

private def numberGraphFormEvaluation (u v : PhononNumberFormGraph) :
    Spatial.Analysis.BoundedForm PhononNumberFormGraph →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).comp
    (ContinuousLinearMap.apply' (PhononNumberFormGraph →L[ℂ] ℂ) (starRingEnd ℂ) u)

/-- Actual mixed coefficient series, obtained by continuous evaluation of the convergent form sum. -/
theorem weightedFieldForm_hasSum (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    HasSum (fun j => (t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v))
      (weightedFieldForm b t u v) := by
  have h := (weightedFieldForm_summable b t ht hs).hasSum.mapL (numberGraphFormEvaluation u v)
  simpa only [numberGraphFormEvaluation, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply', ContinuousLinearMap.smul_apply,
    smul_eq_mul, fieldNumberGraphForm_apply, weightedFieldForm, weightedFieldTerm] using h

/-- The literal mixed scalar series of the bounded quadratic field. -/
theorem weightedFieldForm_apply (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    weightedFieldForm b t u v = ∑' j, (t j : ℂ) *
      inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v) :=
  (weightedFieldForm_hasSum b t ht hs u v).tsum_eq.symm

/-- Real mode weights give the required Hermitian form. -/
theorem weightedFieldForm_hermitian (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    weightedFieldForm b t u v = star (weightedFieldForm b t v u) := by
  rw [weightedFieldForm_apply b t ht hs u v, weightedFieldForm_apply b t ht hs v u, tsum_star]
  apply tsum_congr
  intro j
  simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- The real diagonal of the actual weighted field form. -/
def weightedFieldEnergy (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ)
    (u : PhononNumberFormGraph) : ℝ := (weightedFieldForm b t u u).re

private theorem fock_inner_self (x : Spatial.Bosons.BosonicFockSpace) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Exact norm-square series for the real energy. -/
theorem weightedFieldEnergy_hasSum (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : PhononNumberFormGraph) :
    HasSum (fun j => t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) (weightedFieldEnergy b t u) := by
  have h := (weightedFieldForm_hasSum b t ht hs u u).mapL Complex.reCLM
  apply h.congr_fun
  intro j
  change t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2 =
    ((t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) u)).re
  rw [fock_inner_self]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

theorem weightedFieldEnergy_nonneg (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : PhononNumberFormGraph) :
    0 ≤ weightedFieldEnergy b t u := by
  rw [← (weightedFieldEnergy_hasSum b t ht hs u).tsum_eq]
  exact tsum_nonneg (fun j => mul_nonneg (ht j) (sq_nonneg _))

/-- Continuity on the complete original number graph, inherited from the bounded form. -/
theorem weightedFieldEnergy_continuous (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) :
    Continuous (weightedFieldEnergy b t) := by
  have h : Continuous (fun u : PhononNumberFormGraph => weightedFieldForm b t u u) :=
    (weightedFieldForm b t).continuous.clm_apply continuous_id
  exact Complex.continuous_re.comp h

/-- The source sharp number/trace bound, with any proved upper bound on the mode weights. -/
theorem weightedFieldEnergy_le_number_trace (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : PhononNumberFormGraph) :
    weightedFieldEnergy b t u ≤ 4 * c * ‖numberHalfMap u‖ ^ 2 +
      2 * (∑' j, t j) * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 := by
  let A : L → ℝ := fun j =>
    ‖Spatial.Bosons.ordinaryAnnihilation (b j) (Spatial.Bosons.ordinaryAnnihilationRootInput (b j) (numberHalfWeightedInput u))‖ ^ 2
  let s : ℝ := ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2
  have hA : HasSum A (‖numberHalfMap u‖ ^ 2) :=
    occupation_annihilation_sum_hasSum b (numberHalfWeightedInput u)
  have hphi (j : L) : ‖ordinaryFieldHalfMap (b j) u‖ ^ 2 ≤ 4 * A j + 2 * s :=
    occupation_field_norm_sq_le b j (numberHalfWeightedInput u)
  have hD := (hA.mul_left (4*c)).add (hs.hasSum.mul_left (2*s))
  have hterm (j : L) : t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2 ≤ (4*c) * A j + (2*s) * t j := by
    have ha : 0 ≤ A j := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right (htc j) ha
    calc
      _ ≤ t j * (4 * A j + 2 * s) := mul_le_mul_of_nonneg_left (hphi j) (ht j)
      _ ≤ _ := by nlinarith
  have hE := weightedFieldEnergy_hasSum b t ht hs u
  have hle := hE.summable.tsum_le_tsum hterm hD.summable
  rw [hE.tsum_eq, hD.tsum_eq] at hle
  calc
    _ ≤ (4*c) * ‖numberHalfMap u‖ ^ 2 + (2*s) * (∑' j, t j) := hle
    _ = _ := by dsimp [s]; ring

/-- Explicit absolute convergence of the mixed coefficient series. -/
theorem weightedFieldForm_summable_norm (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    Summable (fun j => ‖(t j : ℂ) *
      inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => ?_) (((hs.mul_left 4).mul_right ‖u‖).mul_right ‖v‖)
  have h := Spatial.Analysis.form_bound (weightedFieldTerm b t j) u v
  change ‖(t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤
    ‖weightedFieldTerm b t j‖ * ‖u‖ * ‖v‖ at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weightedFieldTerm_norm_le b t ht j) (norm_nonneg u)) (norm_nonneg v))

end Spatial.Bosons
