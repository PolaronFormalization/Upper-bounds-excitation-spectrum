import ExcitationUpperBound.Bogoliubov.OccupationLevels
import ExcitationUpperBound.Analysis.Forms.DiagonalVariationalLevels
import Mathlib.Algebra.Module.Submodule.Equiv

/-! The actual occupation energy domain, using the blueprint's reciprocal
sqrt(1+E) coordinates in the existing complete ℓ² space. -/
noncomputable section
open scoped BigOperators InnerProductSpace ENNReal
namespace Spatial.Analysis

abbrev PekarOccupationHilbert := lp (fun _ : PekarOccupation => ℂ) 2

private def occupationBasis : HilbertBasis PekarOccupation ℂ PekarOccupationHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private lemma occupationBasis_apply (m : PekarOccupation) :
    occupationBasis m = lp.single (E := fun _ : PekarOccupation => ℂ) 2 m 1 := by
  classical
  simpa only [occupationBasis, LinearIsometryEquiv.coe_refl, id_eq] using
    occupationBasis.repr_self m

def pekarOccupationGraphWeight (m : PekarOccupation) : ℝ :=
  Real.sqrt (1+pekarOccupationEnergy m)

lemma pekarOccupationGraphWeight_ge_one (m : PekarOccupation) :
    1 ≤ pekarOccupationGraphWeight m := by
  change 1 ≤ Real.sqrt _
  exact (Real.le_sqrt (by norm_num) (add_nonneg zero_le_one (pekarOccupationEnergy_nonneg m))).2 (by
    nlinarith [pekarOccupationEnergy_nonneg m])

private def inverseGraphWeights : lp (fun _ : PekarOccupation => ℂ) ∞ :=
  ⟨fun m => ((pekarOccupationGraphWeight m)⁻¹ : ℝ),
    memℓp_infty ⟨1,by
      rintro _ ⟨m,rfl⟩
      change ‖(((pekarOccupationGraphWeight m)⁻¹ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (pekarOccupationGraphWeight_ge_one m)))]
      exact inv_le_one_of_one_le₀ (pekarOccupationGraphWeight_ge_one m)⟩⟩

/-- Embedding of complete graph coordinates into the original occupation ℓ². -/
def pekarOccupationGraphEmbedding : PekarOccupationHilbert →L[ℂ] PekarOccupationHilbert :=
  occupationBasis.diagonalMultiplier inverseGraphWeights

lemma pekarOccupationGraphEmbedding_apply (f : PekarOccupationHilbert) (m : PekarOccupation) :
    pekarOccupationGraphEmbedding f m = ((pekarOccupationGraphWeight m)⁻¹ : ℂ) * f m := by
  have h := occupationBasis.diagonalMultiplier_repr inverseGraphWeights f m
  change pekarOccupationGraphEmbedding f m = (((pekarOccupationGraphWeight m)⁻¹ : ℝ) : ℂ) * f m at h
  simpa only [Complex.ofReal_inv] using h

lemma pekarOccupationGraphEmbedding_injective : Function.Injective pekarOccupationGraphEmbedding := by
  intro f g h
  apply lp.ext
  funext m
  have hh := congrArg (fun v : PekarOccupationHilbert => v m) h
  rw [pekarOccupationGraphEmbedding_apply,pekarOccupationGraphEmbedding_apply] at hh
  have hw : (pekarOccupationGraphWeight m : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one (pekarOccupationGraphWeight_ge_one m))
  exact mul_left_cancel₀ (inv_ne_zero hw) hh

/-- The form domain has its inherited ambient ℓ² norm for min--max. -/
def pekarOccupationFormDomain : Submodule ℂ PekarOccupationHilbert :=
  pekarOccupationGraphEmbedding.toLinearMap.range

/-- Multiplication by sqrt(1+E), inverse to the original graph embedding. -/
def pekarOccupationGraphCoordinates : pekarOccupationFormDomain ≃ₗ[ℂ] PekarOccupationHilbert :=
  (LinearEquiv.ofInjective pekarOccupationGraphEmbedding.toLinearMap
    pekarOccupationGraphEmbedding_injective).symm

lemma pekarOccupationGraphCoordinates_embedding (u : pekarOccupationFormDomain) :
    pekarOccupationGraphEmbedding (pekarOccupationGraphCoordinates u) = u.val := by
  exact LinearEquiv.ofInjective_symm_apply pekarOccupationGraphEmbedding.toLinearMap
    (h := pekarOccupationGraphEmbedding_injective) u

lemma pekarOccupationGraphCoordinates_apply (u : pekarOccupationFormDomain) (m : PekarOccupation) :
    pekarOccupationGraphCoordinates u m = (pekarOccupationGraphWeight m : ℂ) * u.val m := by
  have h := congrArg (fun v : PekarOccupationHilbert => v m)
    (pekarOccupationGraphCoordinates_embedding u)
  rw [pekarOccupationGraphEmbedding_apply] at h
  have hw : (pekarOccupationGraphWeight m : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one (pekarOccupationGraphWeight_ge_one m))
  rw [← h,mul_inv_cancel_left₀ hw]

/-- Exact diagonal form on its ambient-norm domain. -/
def pekarOccupationEnergyForm : Spatial.Operators.AlgebraicForm pekarOccupationFormDomain :=
  ((innerₛₗ ℂ).comp pekarOccupationGraphCoordinates.toLinearMap).compl₂
    pekarOccupationGraphCoordinates.toLinearMap -
  ((innerₛₗ ℂ).comp pekarOccupationFormDomain.subtype).compl₂
    pekarOccupationFormDomain.subtype

lemma pekarOccupationEnergyForm_apply (u v : pekarOccupationFormDomain) :
    pekarOccupationEnergyForm u v =
      ⟪pekarOccupationGraphCoordinates u,pekarOccupationGraphCoordinates v⟫_ℂ - ⟪u.val,v.val⟫_ℂ := rfl

lemma pekarOccupationEnergyForm_graph_norm (u : pekarOccupationFormDomain) :
    ‖u.val‖^2 + SpatialVariational.energy pekarOccupationEnergyForm u =
      ‖pekarOccupationGraphCoordinates u‖^2 := by
  rw [SpatialVariational.energy,pekarOccupationEnergyForm_apply,Complex.sub_re]
  change ‖u.val‖^2 + (RCLike.re ⟪pekarOccupationGraphCoordinates u,pekarOccupationGraphCoordinates u⟫_ℂ - RCLike.re ⟪u.val,u.val⟫_ℂ) = _
  rw [← norm_sq_eq_re_inner,← norm_sq_eq_re_inner]
  ring

private lemma occupation_hasSum_norm (f : PekarOccupationHilbert) :
    HasSum (fun m => ‖f m‖^2) (‖f‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

/-- The abstract diagonal equality needed by the existing min--max theorem. -/
theorem pekarOccupationEnergyForm_hasSum (u : pekarOccupationFormDomain) :
    HasSum (fun m => pekarOccupationEnergy m * ‖u.val m‖^2)
      (SpatialVariational.energy pekarOccupationEnergyForm u) := by
  have h := (occupation_hasSum_norm (pekarOccupationGraphCoordinates u)).sub
    (occupation_hasSum_norm u.val)
  have ht (m : PekarOccupation) :
      ‖pekarOccupationGraphCoordinates u m‖^2-‖u.val m‖^2 =
        pekarOccupationEnergy m * ‖u.val m‖^2 := by
    rw [pekarOccupationGraphCoordinates_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one (pekarOccupationGraphWeight_ge_one m))),mul_pow]
    have hw : pekarOccupationGraphWeight m ^ 2 = 1+pekarOccupationEnergy m :=
      Real.sq_sqrt (add_nonneg zero_le_one (pekarOccupationEnergy_nonneg m))
    rw [hw]
    ring
  simp_rw [ht] at h
  have hv := pekarOccupationEnergyForm_graph_norm u
  convert h using 1 <;> linarith

lemma pekarOccupationGraphWeight_sq (m : PekarOccupation) :
    pekarOccupationGraphWeight m ^ 2 = 1+pekarOccupationEnergy m :=
  Real.sq_sqrt (add_nonneg zero_le_one (pekarOccupationEnergy_nonneg m))

private lemma occupation_memℓp_iff (f : PekarOccupation → ℂ) :
    Memℓp f 2 ↔ Summable (fun m => ‖f m‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f := f))

private lemma graphWeight_mul_norm_sq (m : PekarOccupation) (z : ℂ) :
    ‖(pekarOccupationGraphWeight m : ℂ)*z‖^2 =
      (1+pekarOccupationEnergy m)*‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (pekarOccupationGraphWeight_ge_one m)),
    mul_pow,pekarOccupationGraphWeight_sq]

/-- This is exactly the finite-energy domain in the blueprint, not a smaller core. -/
theorem mem_pekarOccupationFormDomain_iff (c : PekarOccupationHilbert) :
    c ∈ pekarOccupationFormDomain ↔ Summable (fun m => pekarOccupationEnergy m * ‖c m‖^2) := by
  constructor
  · intro hc
    exact (pekarOccupationEnergyForm_hasSum ⟨c,hc⟩).summable
  · intro hc
    have hs : Summable (fun m => (1+pekarOccupationEnergy m)*‖c m‖^2) := by
      simpa only [add_mul,one_mul] using (occupation_hasSum_norm c).summable.add hc
    let f : PekarOccupationHilbert :=
      ⟨fun m => (pekarOccupationGraphWeight m : ℂ)*c m,
        occupation_memℓp_iff _ |>.2 (by simpa only [graphWeight_mul_norm_sq] using hs)⟩
    refine ⟨f,?_⟩
    apply lp.ext
    funext m
    change pekarOccupationGraphEmbedding f m = c m
    rw [pekarOccupationGraphEmbedding_apply]
    change (pekarOccupationGraphWeight m : ℂ)⁻¹ * ((pekarOccupationGraphWeight m : ℂ)*c m) = c m
    apply inv_mul_cancel_left₀
    exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one (pekarOccupationGraphWeight_ge_one m))

/-- Coordinate vectors belong to the full form domain. -/
def pekarOccupationFormSingle (m : PekarOccupation) (z : ℂ) : pekarOccupationFormDomain :=
  ⟨lp.single (E := fun _ : PekarOccupation => ℂ) 2 m z,(mem_pekarOccupationFormDomain_iff _).2 (by
    classical
    have h : (fun p => pekarOccupationEnergy p * ‖lp.single (E := fun _ : PekarOccupation => ℂ) 2 m z p‖^2) =
        (fun p => if p = m then pekarOccupationEnergy m * ‖z‖^2 else 0) := by
      funext p
      by_cases hp : p = m <;> simp [hp,lp.single_apply]
    rw [h]
    exact (hasSum_ite_eq m _).summable)⟩

lemma pekarOccupationGraphCoordinates_single (m : PekarOccupation) (z : ℂ) :
    pekarOccupationGraphCoordinates (pekarOccupationFormSingle m z) =
      lp.single (E := fun _ : PekarOccupation => ℂ) 2 m ((pekarOccupationGraphWeight m : ℂ)*z) := by
  classical
  apply lp.ext
  funext p
  rw [pekarOccupationGraphCoordinates_apply]
  change _ * lp.single (E := fun _ : PekarOccupation => ℂ) 2 m z p = _
  by_cases hp : p = m <;> simp [hp,lp.single_apply]

/-- Completeness in the graph norm, expressed in its exact isometric coordinates. -/
theorem pekarOccupationEnergyForm_graph_complete (u : ℕ → pekarOccupationFormDomain)
    (hu : CauchySeq (fun n => pekarOccupationGraphCoordinates (u n))) :
    ∃ v : pekarOccupationFormDomain,
      Filter.Tendsto (fun n => pekarOccupationGraphCoordinates (u n)) Filter.atTop
        (nhds (pekarOccupationGraphCoordinates v)) := by
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨pekarOccupationGraphCoordinates.symm f,?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using hf

/-- Finite coordinate vectors approximate every domain vector in the graph norm. -/
theorem pekarOccupationEnergyForm_finite_core (u : pekarOccupationFormDomain) :
    HasSum (fun m => pekarOccupationGraphCoordinates (pekarOccupationFormSingle m (u.val m)))
      (pekarOccupationGraphCoordinates u) := by
  simp_rw [pekarOccupationGraphCoordinates_single,
    ← pekarOccupationGraphCoordinates_apply u]
  exact lp.hasSum_single (by norm_num) _

/-- Actual least occupation energies are the inherited form min--max values. -/
theorem pekarOccupationEnergyForm_minmax (n : ℕ) :
    SpatialVariational.minmaxValue pekarOccupationEnergyForm (n+1) = pekarOccupationLevel n := by
  classical
  let c : pekarOccupationFormDomain →ₗ[ℂ] (PekarOccupation → ℂ) :=
    { toFun := fun u m => u.val m
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let idx : Fin (n+1) → PekarOccupation := fun i => pekarOrderedOccupation i.val
  let e : Fin (n+1) → pekarOccupationFormDomain := fun i => pekarOccupationFormSingle (idx i) 1
  have hi : Function.Injective idx := pekarOrderedOccupation_injective.comp Fin.val_injective
  have he : LinearIndependent ℂ e := by
    apply LinearIndependent.of_comp pekarOccupationFormDomain.subtype
    have heq : (pekarOccupationFormDomain.subtype ∘ e) = occupationBasis ∘ idx := by
      funext i
      exact (occupationBasis_apply (idx i)).symm
    rw [heq]
    exact occupationBasis.orthonormal.linearIndependent.comp idx hi
  apply SpatialVariational.minmaxValue_eq_of_diagonal pekarOccupationEnergyForm c
    pekarOccupationEnergy (fun u => occupation_hasSum_norm u.val)
    pekarOccupationEnergyForm_hasSum 0 pekarOccupationEnergy_nonneg n idx e he
  · intro i m
    change lp.single (E := fun _ : PekarOccupation => ℂ) 2 (idx i) 1 m = _
    by_cases hm : m = idx i <;> simp [lp.single_apply,hm]
  · intro i
    exact pekarOccupationLevel_monotone (Nat.le_of_lt_succ i.isLt)
  · intro m hm
    apply pekarOccupationLevel_le_unused n m
    intro k hk hkm
    exact hm ⟨k,hk⟩ hkm.symm

/-- Equality of energy and unscaled number form domains. -/
theorem pekarOccupation_energy_number_summable_iff (c : PekarOccupationHilbert) :
    Summable (fun m => pekarOccupationEnergy m * ‖c m‖^2) ↔
      Summable (fun m => (pekarOccupationNumber m : ℝ) * ‖c m‖^2) := by
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun m => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (fun m => ?_) (h.div_const internalHessianFrequency)
    apply (le_div_iff₀ internalHessianFrequency_pos).2
    have hh := mul_le_mul_of_nonneg_right (pekarOccupationEnergy_number_bounds m).1 (sq_nonneg ‖c m‖)
    nlinarith
  · intro h
    exact Summable.of_nonneg_of_le
      (fun m => mul_nonneg (pekarOccupationEnergy_nonneg m) (sq_nonneg _))
      (fun m => mul_le_mul_of_nonneg_right (pekarOccupationEnergy_number_bounds m).2 (sq_nonneg _)) h

lemma pekarOccupationEnergyForm_number_bounds (u : pekarOccupationFormDomain) :
    internalHessianFrequency * (∑' m, (pekarOccupationNumber m : ℝ)*‖u.val m‖^2) ≤
      SpatialVariational.energy pekarOccupationEnergyForm u ∧
    SpatialVariational.energy pekarOccupationEnergyForm u ≤
      ∑' m, (pekarOccupationNumber m : ℝ)*‖u.val m‖^2 := by
  have he := pekarOccupationEnergyForm_hasSum u
  have hn := (pekarOccupation_energy_number_summable_iff u.val).1 he.summable
  constructor
  · have hh := Summable.tsum_le_tsum
      (fun m => mul_le_mul_of_nonneg_right (pekarOccupationEnergy_number_bounds m).1 (sq_nonneg ‖u.val m‖))
      (by simpa only [mul_assoc] using hn.mul_left internalHessianFrequency) he.summable
    simpa only [mul_assoc,tsum_mul_left,he.tsum_eq] using hh
  · have hh := Summable.tsum_le_tsum
      (fun m => mul_le_mul_of_nonneg_right (pekarOccupationEnergy_number_bounds m).2 (sq_nonneg ‖u.val m‖))
      he.summable hn
    simpa only [he.tsum_eq] using hh

/-- The unscaled number graph weight on the same full occupation domain. -/
def pekarOccupationNumberGraphWeight (m : PekarOccupation) : ℝ :=
  Real.sqrt (1+(pekarOccupationNumber m : ℝ))

lemma pekarOccupationNumberGraphWeight_pos (m : PekarOccupation) :
    0 < pekarOccupationNumberGraphWeight m := by
  apply Real.sqrt_pos.2
  positivity

private lemma numberGraphWeight_mul_norm_sq (m : PekarOccupation) (z : ℂ) :
    ‖(pekarOccupationNumberGraphWeight m : ℂ)*z‖^2 =
      (1+(pekarOccupationNumber m : ℝ))*‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pekarOccupationNumberGraphWeight_pos m),mul_pow]
  rw [pekarOccupationNumberGraphWeight,Real.sq_sqrt (by positivity)]

/-- Number graph coordinates use the original lp carrier, not a replacement
Fock space or a graph-norm assumption. -/
def pekarOccupationNumberGraphCoordinates : pekarOccupationFormDomain →ₗ[ℂ] PekarOccupationHilbert where
  toFun u := ⟨fun m => (pekarOccupationNumberGraphWeight m : ℂ)*u.val m,by
    apply (occupation_memℓp_iff _).2
    simp_rw [numberGraphWeight_mul_norm_sq,add_mul,one_mul]
    exact (occupation_hasSum_norm u.val).summable.add
      ((pekarOccupation_energy_number_summable_iff u.val).1
        (pekarOccupationEnergyForm_hasSum u).summable)⟩
  map_add' u v := by
    apply lp.ext
    funext m
    change _ * (u.val m+v.val m) = _ * u.val m + _ * v.val m
    ring
  map_smul' a u := by
    apply lp.ext
    funext m
    change _ * (a*u.val m) = a * (_ * u.val m)
    ring

lemma pekarOccupationNumberGraphCoordinates_apply (u : pekarOccupationFormDomain) (m : PekarOccupation) :
    pekarOccupationNumberGraphCoordinates u m = (pekarOccupationNumberGraphWeight m : ℂ)*u.val m := rfl

lemma pekarOccupationNumberGraphCoordinates_norm_sq (u : pekarOccupationFormDomain) :
    ‖pekarOccupationNumberGraphCoordinates u‖^2 =
      ‖u.val‖^2 + ∑' m, (pekarOccupationNumber m : ℝ)*‖u.val m‖^2 := by
  have hn := (pekarOccupation_energy_number_summable_iff u.val).1
    (pekarOccupationEnergyForm_hasSum u).summable
  have ht := (occupation_hasSum_norm u.val).add hn.hasSum
  have hs := occupation_hasSum_norm (pekarOccupationNumberGraphCoordinates u)
  simp_rw [pekarOccupationNumberGraphCoordinates_apply,numberGraphWeight_mul_norm_sq,add_mul,one_mul] at hs
  exact hs.unique ht

lemma pekarOccupationNumberGraphCoordinates_single (m : PekarOccupation) (z : ℂ) :
    pekarOccupationNumberGraphCoordinates (pekarOccupationFormSingle m z) =
      lp.single (E := fun _ : PekarOccupation => ℂ) 2 m ((pekarOccupationNumberGraphWeight m : ℂ)*z) := by
  classical
  apply lp.ext
  funext p
  rw [pekarOccupationNumberGraphCoordinates_apply]
  change _ * lp.single (E := fun _ : PekarOccupation => ℂ) 2 m z p = _
  by_cases hp : p = m <;> simp [hp,lp.single_apply]

/-- The same finite coordinate approximants are a core for the number graph. -/
theorem pekarOccupationNumberForm_finite_core (u : pekarOccupationFormDomain) :
    HasSum (fun m => pekarOccupationNumberGraphCoordinates (pekarOccupationFormSingle m (u.val m)))
      (pekarOccupationNumberGraphCoordinates u) := by
  simp_rw [pekarOccupationNumberGraphCoordinates_single,
    ← pekarOccupationNumberGraphCoordinates_apply u]
  exact lp.hasSum_single (by norm_num) _

lemma pekarOccupationEnergyForm_nonnegative (u : pekarOccupationFormDomain) :
    0 ≤ SpatialVariational.energy pekarOccupationEnergyForm u := by
  rw [← (pekarOccupationEnergyForm_hasSum u).tsum_eq]
  exact tsum_nonneg (fun m => mul_nonneg (pekarOccupationEnergy_nonneg m) (sq_nonneg _))

lemma pekarOccupationEnergyForm_hermitian (u v : pekarOccupationFormDomain) :
    pekarOccupationEnergyForm u v = star (pekarOccupationEnergyForm v u) := by
  simp only [pekarOccupationEnergyForm_apply,← starRingEnd_apply,map_sub,inner_conj_symm]

end Spatial.Analysis
