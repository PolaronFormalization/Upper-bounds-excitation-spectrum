import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingNumberOperator
import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleBounds
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingBounds

/-! Strong number powers of the actual finite squeezed states.

Every domain statement is obtained from the maximal sector graph and the exact
conjugated number operator. The finite-particle core is invariant on the
unsqueezed side, so the argument iterates without a domain assumption.
-/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

theorem HasParticleNumberAtMost.zero (m : ℕ) :
    HasParticleNumberAtMost m (0 : Spatial.Bosons.BosonicFockSpace) := fun _ _ => rfl

theorem HasParticleNumberAtMost.add {m : ℕ} {u v : Spatial.Bosons.BosonicFockSpace}
    (hu : HasParticleNumberAtMost m u) (hv : HasParticleNumberAtMost m v) :
    HasParticleNumberAtMost m (u+v) := by
  intro n hn
  change u n + v n = 0
  rw [hu n hn, hv n hn, add_zero]

theorem HasParticleNumberAtMost.smul {m : ℕ} {u : Spatial.Bosons.BosonicFockSpace}
    (hu : HasParticleNumberAtMost m u) (c : ℂ) :
    HasParticleNumberAtMost m (c • u) := by
  intro n hn
  change c • u n = 0
  rw [hu n hn, smul_zero]

theorem HasParticleNumberAtMost.sum {I : Type*} (s : Finset I) {m : ℕ}
    (u : I → Spatial.Bosons.BosonicFockSpace) (hu : ∀ i ∈ s, HasParticleNumberAtMost m (u i)) :
    HasParticleNumberAtMost m (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using HasParticleNumberAtMost.zero m
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)))

theorem finiteSqueezingShiftedNumberOperator_support
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    HasParticleNumberAtMost (m+2) (finiteSqueezingShiftedNumberOperator b d v).val := by
  simp only [finiteSqueezingShiftedNumberOperator, finiteSqueezingNumberOperator,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul]
  apply HasParticleNumberAtMost.add
  · apply HasParticleNumberAtMost.add
    · apply HasParticleNumberAtMost.add
      · apply HasParticleNumberAtMost.add
        · exact (finiteParticleNumber_support m v hv).mono (by omega)
        · apply HasParticleNumberAtMost.sum
          intro i hi
          exact ((finiteParticleCreation_support (b (Sum.inl i)) m
            (finiteParticleAnnihilation (b (Sum.inl i)) v)
            (finiteParticleAnnihilation_support (b (Sum.inl i)) m v hv)).mono (by omega)).smul _
      · exact (hv.mono (by omega)).smul _
    · apply HasParticleNumberAtMost.smul
      apply HasParticleNumberAtMost.sum
      intro i hi
      apply HasParticleNumberAtMost.smul
      simpa only [Nat.add_assoc] using
        finiteParticleField_support (b (Sum.inl i)) (m+1)
          (finiteParticleField (b (Sum.inl i)) v)
          (finiteParticleField_support (b (Sum.inl i)) m v hv)
  · exact hv.mono (by omega)

/-- Exact integer-power conjugation, sector by sector. -/
theorem finiteSqueezingShiftedNumberOperator_pow_sector
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (r : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (n : ℕ) :
    (finiteModePhysicalDilation b d hd (((finiteSqueezingShiftedNumberOperator b d)^r) v).val) n =
      (((n : ℂ)+1)^r) • (finiteModePhysicalDilation b d hd v.val) n := by
  induction r with
  | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, finiteSqueezingShiftedNumberOperator_sector, ih,
      pow_succ', mul_smul]

/-- The finite squeezed vectors belong to every integer power of N+1,
with the exact value on the unsqueezed finite-particle core. -/
theorem finiteSqueezing_numberPower_graph
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (r : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    (finiteModePhysicalDilation b d hd v.val,
      finiteModePhysicalDilation b d hd (((finiteSqueezingShiftedNumberOperator b d)^r) v).val) ∈
        (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).graph := by
  apply (Spatial.Bosons.scalarDiagonal_graph_iff Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^(r : ℝ)) _).2
  intro n
  rw [finiteSqueezingShiftedNumberOperator_pow_sector, Real.rpow_natCast,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

theorem finiteSqueezing_mem_numberPower
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (r : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    finiteModePhysicalDilation b d hd v.val ∈ (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).domain := by
  obtain ⟨u, hu, _⟩ := (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).mem_graph_iff.mp
    (finiteSqueezing_numberPower_graph b d hd r v)
  change u.val = finiteModePhysicalDilation b d hd v.val at hu
  rw [← hu]
  exact u.property

theorem finiteSqueezing_numberPower_norm
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (r : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)
      ⟨finiteModePhysicalDilation b d hd v.val, finiteSqueezing_mem_numberPower b d hd r v⟩‖ =
      ‖(((finiteSqueezingShiftedNumberOperator b d)^r) v).val‖ := by
  have h := (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).mem_graph_snd_inj
    ((Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r : ℝ)).mem_graph
      ⟨finiteModePhysicalDilation b d hd v.val, finiteSqueezing_mem_numberPower b d hd r v⟩)
    (finiteSqueezing_numberPower_graph b d hd r v) rfl
  rw [h, LinearIsometryEquiv.norm_map]

end Spatial.Bosons
