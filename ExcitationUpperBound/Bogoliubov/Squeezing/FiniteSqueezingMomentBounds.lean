import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingNumberPowers

/-! Uniform higher-number bounds for finite squeezing. The constants depend on
the response gap and trace, and not on the number of squeezed modes. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

private theorem frequency_difference_bound {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) :
    |Real.sqrt (1-d)-1| ≤ d := by
  have h0 := Real.sqrt_nonneg (1-d)
  have h1 := responseFrequency_le_one hd
  have hs := responseFrequency_sq hd1.le
  change Real.sqrt (1-d) ≤ 1 at h1
  change Real.sqrt (1-d)^2 = 1-d at hs
  rw [abs_of_nonpos (by linarith)]
  nlinarith

private theorem inverse_frequency_weight_bound {d β : ℝ} (hβ : 0 < β)
    (hd : 0 ≤ d) (hgap : β ≤ 1-d) :
    |d / Real.sqrt (1-d)| ≤ d/β := by
  have hd1 : d < 1 := by linarith
  have hν := responseFrequency_pos hd1
  have h1 := responseFrequency_le_one hd
  have hs := responseFrequency_sq hd1.le
  change 0 < Real.sqrt (1-d) at hν
  change Real.sqrt (1-d) ≤ 1 at h1
  change Real.sqrt (1-d)^2 = 1-d at hs
  have hbν : β ≤ Real.sqrt (1-d) := by nlinarith
  rw [abs_of_nonneg (div_nonneg hd hν.le)]
  exact div_le_div_of_nonneg_left hd hβ hbν

/-- One uniform coefficient for all particle bandwidth and moment estimates. -/
def finiteSqueezingMomentConstant (β T : ℝ) : ℝ := 2 + 2*T + T/β

theorem finiteSqueezingMomentConstant_nonneg {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) :
    0 ≤ finiteSqueezingMomentConstant β T := by
  unfold finiteSqueezingMomentConstant
  positivity

/-- The actual conjugated N+1 grows at most linearly in the input bandwidth. -/
theorem finiteSqueezingShiftedNumberOperator_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    {β T : ℝ} (hβ : 0 < β) (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i)
    (htrace : ∑ i, d i ≤ T) (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    ‖(finiteSqueezingShiftedNumberOperator b d v).val‖ ≤
      finiteSqueezingMomentConstant β T * ((m : ℝ)+2) * ‖v.val‖ := by
  have hd1 : ∀ i, d i < 1 := fun i => by linarith [hgap i]
  have hT : 0 ≤ T := (Finset.sum_nonneg (fun i _ => hd i)).trans htrace
  have hν : ∀ i, |Real.sqrt (1-d i)-1| ≤ d i :=
    fun i => frequency_difference_bound (hd i) (hd1 i)
  have hN := finiteParticleNumber_norm_le m v hv
  have hA : ‖∑ i, ((Real.sqrt (1-d i)-1 : ℝ) : ℂ) •
      (finiteParticleCreation (b (Sum.inl i)) (finiteParticleAnnihilation (b (Sum.inl i)) v)).val‖ ≤
      T * ((m : ℝ)+2) * ‖v.val‖ := by
    calc
      _ ≤ ∑ i, d i * (((m : ℝ)+1) * ‖v.val‖) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul (hν i) _ (norm_nonneg _) (hd i)
        simpa only [b.orthonormal.1, one_pow, one_mul] using
          finiteParticleModalNumber_norm_le (b (Sum.inl i)) m v hv
      _ = (∑ i, d i) * ((m : ℝ)+1) * ‖v.val‖ := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := by gcongr <;> norm_num
  have hscalar : ‖((((1/2 : ℝ) * ∑ i, (Real.sqrt (1-d i)-1) : ℝ) : ℂ) • v.val)‖ ≤
      (T/2) * ((m : ℝ)+2) * ‖v.val‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    have habs : |∑ i, (Real.sqrt (1-d i)-1)| ≤ T :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (fun i _ => hν i)).trans htrace)
    calc
      _ ≤ ((1/2 : ℝ) * T) * ‖v.val‖ := by gcongr
      _ ≤ _ := by
        have hm : 1 ≤ (m : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have ht : 0 ≤ T/2 := by positivity
        nlinarith [norm_nonneg v.val, mul_nonneg ht (norm_nonneg v.val),
          mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg ht (norm_nonneg v.val))]
  have hF : ‖(1/4 : ℂ) • ∑ i, ((d i / Real.sqrt (1-d i) : ℝ) : ℂ) •
      (finiteParticleField (b (Sum.inl i)) (finiteParticleField (b (Sum.inl i)) v)).val‖ ≤
      (T/β) * ((m : ℝ)+2) * ‖v.val‖ := by
    rw [norm_smul]
    norm_num only [norm_div, norm_one, Complex.norm_ofNat]
    have hf : ‖∑ i, ((d i / Real.sqrt (1-d i) : ℝ) : ℂ) •
        (finiteParticleField (b (Sum.inl i)) (finiteParticleField (b (Sum.inl i)) v)).val‖ ≤
        (T/β) * (4*((m : ℝ)+2)*‖v.val‖) := by
      calc
        _ ≤ ∑ i, (d i/β) * (4*((m : ℝ)+2)*‖v.val‖) := by
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_mul (inverse_frequency_weight_bound hβ (hd i) (hgap i)) _
            (norm_nonneg _) (div_nonneg (hd i) hβ.le)
          simpa only [b.orthonormal.1, one_pow, mul_one] using
            finiteParticleFieldSquare_norm_le (b (Sum.inl i)) m v hv
        _ = ((∑ i, d i)/β) * (4*((m : ℝ)+2)*‖v.val‖) := by
          rw [← Finset.sum_mul, Finset.sum_div]
        _ ≤ _ := by gcongr
    calc
      _ ≤ (1/4 : ℝ) * ((T/β)*(4*((m : ℝ)+2)*‖v.val‖)) :=
        mul_le_mul_of_nonneg_left hf (by norm_num)
      _ = _ := by ring
  simp only [finiteSqueezingShiftedNumberOperator, finiteSqueezingNumberOperator,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
  calc
    _ ≤ ‖(finiteParticleNumber v).val‖ +
        ‖∑ i, ((Real.sqrt (1-d i)-1 : ℝ) : ℂ) •
          (finiteParticleCreation (b (Sum.inl i)) (finiteParticleAnnihilation (b (Sum.inl i)) v)).val‖ +
        ‖((((1/2 : ℝ) * ∑ i, (Real.sqrt (1-d i)-1) : ℝ) : ℂ) • v.val)‖ +
        ‖(1/4 : ℂ) • ∑ i, ((d i/Real.sqrt (1-d i) : ℝ) : ℂ) •
          (finiteParticleField (b (Sum.inl i)) (finiteParticleField (b (Sum.inl i)) v)).val‖ +
        ‖v.val‖ := by
      repeat first | apply (norm_add_le _ _).trans | apply add_le_add_right | apply add_le_add
      all_goals exact le_refl _
    _ ≤ (m : ℝ)*‖v.val‖ + T*((m : ℝ)+2)*‖v.val‖ +
        (T/2)*((m : ℝ)+2)*‖v.val‖ + (T/β)*((m : ℝ)+2)*‖v.val‖ + ‖v.val‖ := by
      gcongr
    _ ≤ _ := by
      unfold finiteSqueezingMomentConstant
      have hTv : 0 ≤ T * ‖v.val‖ := mul_nonneg hT (norm_nonneg _)
      have hTmv : 0 ≤ T * (m : ℝ) * ‖v.val‖ := by positivity
      nlinarith [norm_nonneg v.val, mul_nonneg (Nat.cast_nonneg m) (norm_nonneg v.val)]

/-- Each conjugated number factor raises the finite-particle bandwidth by at most two. -/
theorem finiteSqueezingShiftedNumberOperator_pow_support
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (r m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost (m+2*r)
      (((finiteSqueezingShiftedNumberOperator b d)^r) v).val := by
  induction r with
  | zero => simpa only [mul_zero, add_zero, pow_zero, one_apply_eq_self] using hv
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := finiteSqueezingShiftedNumberOperator_support b d (m+2*r)
      (((finiteSqueezingShiftedNumberOperator b d)^r) v) ih
    convert h using 1 <;> omega

/-- Factorial growth of every integer number power, uniformly in the number
of squeezing modes. The original state may be any finite-particle vector. -/
theorem finiteSqueezingShiftedNumberOperator_pow_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    {β T : ℝ} (hβ : 0 < β) (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i)
    (htrace : ∑ i, d i ≤ T) (r m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    ‖(((finiteSqueezingShiftedNumberOperator b d)^r) v).val‖ ≤
      (2 * finiteSqueezingMomentConstant β T * ((m : ℝ)+1))^r *
        (r.factorial : ℝ) * ‖v.val‖ := by
  have hT : 0 ≤ T := (Finset.sum_nonneg (fun i _ => hd i)).trans htrace
  have hC := finiteSqueezingMomentConstant_nonneg hβ hT
  induction r with
  | zero => simp only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, one_mul, le_refl]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hb := finiteSqueezingShiftedNumberOperator_norm_le b d hβ hd hgap htrace
      (m+2*r) (((finiteSqueezingShiftedNumberOperator b d)^r) v)
      (finiteSqueezingShiftedNumberOperator_pow_support b d r m v hv)
    have hband : ((m+2*r : ℕ) : ℝ)+2 ≤ 2*((m : ℝ)+1)*((r : ℝ)+1) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) r)]
    calc
      _ ≤ finiteSqueezingMomentConstant β T * (2*((m : ℝ)+1)*((r : ℝ)+1)) *
          ((2*finiteSqueezingMomentConstant β T*((m : ℝ)+1))^r *
            (r.factorial : ℝ) * ‖v.val‖) := by
        exact hb.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hband hC) ih (norm_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ, Nat.factorial_succ]; push_cast; ring

/-- A uniform bound for the actual maximal number power of a squeezed vector. -/
theorem finiteSqueezing_numberPower_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T : ℝ} (hβ : 0 < β)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (r m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)
      ⟨finiteModePhysicalDilation b d hd1 v.val, finiteSqueezing_mem_numberPower b d hd1 r v⟩‖ ≤
      (2 * finiteSqueezingMomentConstant β T * ((m : ℝ)+1))^r *
        (r.factorial : ℝ) * ‖v.val‖ := by
  rw [finiteSqueezing_numberPower_norm]
  exact finiteSqueezingShiftedNumberOperator_pow_norm_le b d hβ hd hgap htrace r m v hv

end Spatial.Bosons
