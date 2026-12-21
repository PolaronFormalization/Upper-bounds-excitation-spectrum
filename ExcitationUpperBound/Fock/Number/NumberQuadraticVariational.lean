import ExcitationUpperBound.Fock.Number.NumberQuadraticForm
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import ExcitationUpperBound.Analysis.Forms.VariationalOrder
import ExcitationUpperBound.Analysis.Forms.VariationalAffine
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeMatrixElements

/-! SpatialVariational comparison on the original Nhalf domain with its ambient Fock norm. -/
noncomputable section
open scoped InnerProductSpace Classical
namespace Spatial.Bosons
variable {L : Type*}

private def numberFormRawInclusion : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain →ₗ[ℂ]
    (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).domain :=
  Submodule.inclusion (le_of_eq phononNumberFormGraph_domain.symm)

/-- The proved number graph representative; no change to the domain's ambient norm. -/
def numberFormDomainGraphMap : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain →ₗ[ℂ] PhononNumberFormGraph :=
  (Spatial.Bosons.numberDomainIsometry Spatial.Bosons.Sector (1/2) (by norm_num)).symm.toLinearMap.comp
    ((Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).product.comp numberFormRawInclusion)

theorem numberFormDomainGraphMap_eq (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    numberFormDomainGraphMap u = numberHalfGraphInput u := by
  apply (Spatial.Bosons.numberDomainIsometry Spatial.Bosons.Sector (1/2) (by norm_num)).injective
  change (Spatial.Bosons.numberDomainIsometry Spatial.Bosons.Sector (1/2) (by norm_num))
    ((Spatial.Bosons.numberDomainIsometry Spatial.Bosons.Sector (1/2) (by norm_num)).symm
      ((Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).product (numberFormRawInclusion u))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).product (numberFormRawInclusion u) =
    (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).product (show
      (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).domain from numberHalfGraphInput u)
  apply congrArg (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).product
  apply Subtype.ext
  rfl

@[simp] theorem numberFormDomainGraphMap_embedding (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    numberDomainEmbedding (1/2) (by norm_num) (numberFormDomainGraphMap u) = u.val := by
  rw [numberFormDomainGraphMap_eq]
  exact numberHalfGraphInput_embedding u

@[simp] theorem numberFormDomainGraphMap_number (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    numberHalfMap (numberFormDomainGraphMap u) = Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u := by
  rw [numberFormDomainGraphMap_eq]
  exact numberHalfGraphInput_value u

/-- The actual quadratic form on the inherited, ambient-norm Nhalf domain. -/
def numberDomainQuadraticForm (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) :
    Spatial.Operators.AlgebraicForm (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain :=
  ((numberQuadraticPairing b t).comp numberFormDomainGraphMap).compl₂ numberFormDomainGraphMap

/-- A finite cutoff is the same form with the actual mode weights retained. -/
def truncatedNumberDomainQuadraticForm (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) (s : Finset L) :
    Spatial.Operators.AlgebraicForm (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain :=
  numberDomainQuadraticForm b (fieldWeightCutoff t s)

theorem numberDomainQuadraticForm_energy (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (numberDomainQuadraticForm b t) u =
      numberQuadraticEnergy b t (numberFormDomainGraphMap u) := by
  unfold SpatialVariational.energy
  change (numberQuadraticPairing b t (numberFormDomainGraphMap u) (numberFormDomainGraphMap u)).re = _
  rw [numberQuadraticPairing_self b t ht hs, Complex.ofReal_re]

theorem truncatedNumberDomainQuadraticForm_energy (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (truncatedNumberDomainQuadraticForm b t s) u =
      truncatedNumberQuadraticEnergy b t s (numberFormDomainGraphMap u) := by
  rw [truncatedNumberDomainQuadraticForm, numberDomainQuadraticForm_energy b _
    (fieldWeightCutoff_nonneg t ht s) (fieldWeightCutoff_summable t ht hs s)]
  unfold numberQuadraticEnergy truncatedNumberQuadraticEnergy
  rw [weightedFieldEnergy_cutoff b t ht hs]

private def occupationNumberDomainVector (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (x : L →₀ ℕ) :
    (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain := numberHalfWeightedInput (occupationNumberGraphVector b x)

private theorem occupationNumberDomainVector_val (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (x : L →₀ ℕ) :
    (occupationNumberDomainVector b x).val = occupationFockVector b x :=
  numberDomainEmbedding_occupationNumberGraphVector b x

/-- Finite occupation vectors supply every required trial dimension in the actual domain. -/
theorem numberDomain_trialSubspaces_nonempty (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (j : L) (n : ℕ) :
    (SpatialVariational.trialSubspaces (E := (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) n).Nonempty := by
  have hi : Function.Injective (fun i : Fin n => Finsupp.single j i.val) := by
    intro i k h
    apply Fin.ext
    simpa only [Finsupp.single_eq_same] using congrArg (fun x : L →₀ ℕ => x j) h
  have hli := ((occupationFockVector_orthonormal b).comp (fun i : Fin n => Finsupp.single j i.val) hi).linearIndependent
  have hdom : LinearIndependent ℂ (fun i : Fin n => occupationNumberDomainVector b (Finsupp.single j i.val)) := by
    apply LinearIndependent.of_comp (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain.subtype
    simpa only [Function.comp_def, Submodule.subtype_apply, occupationNumberDomainVector_val] using hli
  exact SpatialVariational.trialSubspaces_nonempty_of_linearIndependent hdom

/-- The semiboundedness estimate uses the ambient norm, as required by variational values. -/
theorem numberDomainQuadraticForm_lower (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    (-(1/2 : ℝ) * (∑' j, t j)) * ‖u‖ ^ 2 ≤ SpatialVariational.energy (numberDomainQuadraticForm b t) u := by
  rw [numberDomainQuadraticForm_energy b t ht hs]
  have h := numberQuadraticEnergy_lower b t ht hs c hc htc (numberFormDomainGraphMap u)
  rw [numberFormDomainGraphMap_embedding] at h
  have hN := mul_nonneg (sub_pos.mpr hc1).le (sq_nonneg ‖numberHalfMap (numberFormDomainGraphMap u)‖)
  change (-(1/2 : ℝ) * (∑' j, t j)) * ‖u.val‖ ^ 2 ≤ _
  nlinarith

/-- Full-versus-finite form order on the exact same ambient-norm domain. -/
theorem numberDomainQuadraticForm_order (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (numberDomainQuadraticForm b t) u ≤
      SpatialVariational.energy (truncatedNumberDomainQuadraticForm b t s) u := by
  rw [numberDomainQuadraticForm_energy b t ht hs,
    truncatedNumberDomainQuadraticForm_energy b t ht hs s]
  exact (numberQuadraticEnergy_order b t ht hs s (numberFormDomainGraphMap u)).1

/-- The pointwise affine comparison used by the source minmax convergence argument.
It remains valid when the full quadratic energy is negative. -/
theorem numberDomainQuadraticForm_affine_upper (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (truncatedNumberDomainQuadraticForm b t s) u ≤
      (1 + fieldTraceTail t s / (1-c)) * SpatialVariational.energy (numberDomainQuadraticForm b t) u +
        fieldTraceTail t s * (1 + (∑' j, t j) / (2 * (1-c))) * ‖u‖ ^ 2 := by
  rw [truncatedNumberDomainQuadraticForm_energy b t ht hs s, numberDomainQuadraticForm_energy b t ht hs]
  let δ := fieldTraceTail t s
  let η := 1-c
  let T := ∑' j, t j
  let N := ‖numberHalfMap (numberFormDomainGraphMap u)‖ ^ 2
  let r := ‖u.val‖ ^ 2
  let e := numberQuadraticEnergy b t (numberFormDomainGraphMap u)
  change truncatedNumberQuadraticEnergy b t s (numberFormDomainGraphMap u) ≤
    (1 + δ/η) * e + δ * (1 + T/(2*η)) * r
  have hη : 0 < η := sub_pos.mpr hc1
  have hδ : 0 ≤ δ := fieldTraceTail_nonneg t ht s
  have hL := numberQuadraticEnergy_lower b t ht hs c hc htc (numberFormDomainGraphMap u)
  have htail := (numberQuadraticEnergy_tail b t ht hs s (numberFormDomainGraphMap u)).2
  rw [numberFormDomainGraphMap_embedding] at hL htail
  change η*N - (1/2 : ℝ)*T*r ≤ e at hL
  change truncatedNumberQuadraticEnergy b t s (numberFormDomainGraphMap u) - e ≤ δ*(N+r) at htail
  have hN : N ≤ (e + (1/2 : ℝ)*T*r)/η :=
    (le_div_iff₀ hη).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left
    (show N+r ≤ (e + (1/2 : ℝ)*T*r)/η+r by linarith) hδ
  calc
    _ ≤ e + δ*((e + (1/2 : ℝ)*T*r)/η+r) := by linarith
    _ = _ := by field_simp [ne_of_gt hη] <;> ring

/-- The source's two variational inequalities on the exact ambient-norm domain. -/
theorem numberDomainQuadraticForm_minmax_bounds (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (j : L)
    (t : L → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (s : Finset L)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ i, t i ≤ c) (n : ℕ) (hn : 0 < n) :
    SpatialVariational.minmaxValue (numberDomainQuadraticForm b t) n ≤
      SpatialVariational.minmaxValue (truncatedNumberDomainQuadraticForm b t s) n ∧
    SpatialVariational.minmaxValue (truncatedNumberDomainQuadraticForm b t s) n ≤
      (1 + fieldTraceTail t s / (1-c)) * SpatialVariational.minmaxValue (numberDomainQuadraticForm b t) n +
        fieldTraceTail t s * (1 + (∑' i, t i) / (2*(1-c))) := by
  have htrial := numberDomain_trialSubspaces_nonempty b j n
  have hb := numberDomainQuadraticForm_lower b t ht hs c hc hc1 htc
  have horder := numberDomainQuadraticForm_order b t ht hs s
  constructor
  · exact SpatialVariational.minmaxValue_mono hb hn htrial horder
  · let a := 1 + fieldTraceTail t s / (1-c)
    let C := fieldTraceTail t s * (1 + (∑' i, t i)/(2*(1-c)))
    have ha : 0 < a := by
      have hδ := fieldTraceTail_nonneg t ht s
      have hη : 0 < 1-c := sub_pos.mpr hc1
      dsimp [a]
      positivity
    have hbM (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
        (-(1/2 : ℝ) * (∑' i, t i)) * ‖u‖ ^ 2 ≤
          SpatialVariational.energy (truncatedNumberDomainQuadraticForm b t s) u := (hb u).trans (horder u)
    have hp (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
        SpatialVariational.energy (truncatedNumberDomainQuadraticForm b t s) u ≤
          SpatialVariational.energy (SpatialVariational.affineForm (numberDomainQuadraticForm b t) a C) u := by
      rw [SpatialVariational.energy_affineForm]
      exact numberDomainQuadraticForm_affine_upper b t ht hs s c hc hc1 htc u
    have hm := SpatialVariational.minmaxValue_mono hbM hn htrial hp
    rw [SpatialVariational.minmaxValue_affineForm (numberDomainQuadraticForm b t) ha C hb hn htrial] at hm
    exact hm

/-- Source variational convergence for any finite cutoffs with a vanishing trace tail. -/
theorem numberDomainQuadraticForm_minmax_tendsto (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (j : L)
    (t : L → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ i, t i ≤ c)
    (S : ℕ → Finset L)
    (hδ : Filter.Tendsto (fun M => fieldTraceTail t (S M)) Filter.atTop (nhds 0))
    (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun M => SpatialVariational.minmaxValue (truncatedNumberDomainQuadraticForm b t (S M)) n)
      Filter.atTop (nhds (SpatialVariational.minmaxValue (numberDomainQuadraticForm b t) n)) := by
  let μ := SpatialVariational.minmaxValue (numberDomainQuadraticForm b t) n
  let C := 1 + (∑' i, t i)/(2*(1-c))
  have hcont : Continuous (fun x : ℝ => (1+x/(1-c))*μ + x*C) := by fun_prop
  have hupper : Filter.Tendsto (fun M => (1+fieldTraceTail t (S M)/(1-c))*μ + fieldTraceTail t (S M)*C)
      Filter.atTop (nhds μ) := by
    simpa only [Function.comp_def, zero_div, add_zero, one_mul, zero_mul] using (hcont.tendsto 0).comp hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro M
    exact (numberDomainQuadraticForm_minmax_bounds b j t ht hs (S M) c hc hc1 htc n hn).1
  · intro M
    exact (numberDomainQuadraticForm_minmax_bounds b j t ht hs (S M) c hc hc1 htc n hn).2

/-- The graph field value is the original field applied to the exact same Nhalf vector. -/
theorem numberFormDomainGraphMap_field (f : Spatial.Bosons.OneBoson) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    ordinaryFieldHalfMap f (numberFormDomainGraphMap u) = Spatial.Bosons.ordinaryField f u := by
  have h := ordinaryFieldHalfMap_graph f (numberFormDomainGraphMap u)
  rw [numberFormDomainGraphMap_embedding] at h
  exact (Spatial.Bosons.ordinaryField f).mem_graph_snd_inj h ((Spatial.Bosons.ordinaryField f).mem_graph u) rfl

/-- Literal original-operator formula for the full form on its ambient-norm domain. -/
theorem numberDomainQuadraticForm_energy_eq_series (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (numberDomainQuadraticForm b t) u = ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑' j, t j * ‖Spatial.Bosons.ordinaryField (b j) u‖ ^ 2 := by
  have h := weightedFieldEnergy_hasSum b t ht hs (numberFormDomainGraphMap u)
  simp_rw [numberFormDomainGraphMap_field] at h
  rw [numberDomainQuadraticForm_energy b t ht hs, numberQuadraticEnergy,
    numberFormDomainGraphMap_number, ← h.tsum_eq]

/-- Literal original-operator formula for every finite cutoff on the same domain. -/
theorem truncatedNumberDomainQuadraticForm_energy_eq_sum (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    SpatialVariational.energy (truncatedNumberDomainQuadraticForm b t s) u = ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑ j ∈ s, t j * ‖Spatial.Bosons.ordinaryField (b j) u‖ ^ 2 := by
  rw [truncatedNumberDomainQuadraticForm_energy b t ht hs s, truncatedNumberQuadraticEnergy,
    numberFormDomainGraphMap_number]
  unfold truncatedFieldEnergy
  simp_rw [numberFormDomainGraphMap_field]

end Spatial.Bosons
