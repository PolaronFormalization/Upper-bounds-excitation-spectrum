import ExcitationUpperBound.Pekar.FiniteDiagonal

/-! Exact finite squeezed levels and their limit on the original Fock form domain. -/
noncomputable section
open Spatial.Bosons StrongCoupling.Oscillator Filter
open scoped InnerProductSpace Classical
namespace Spatial.Analysis

private def finiteLevelIndex (M n : ℕ) (i : Fin (n+1)) : PekarFiniteOccupation M :=
  (fun j : Fin M => pekarOrderedOccupation i.val j.val, 0)

private lemma finiteLevelIndex_injective (M n : ℕ)
    (hM : ∀ k < n+1, (pekarOrderedOccupation k).support ⊆ Finset.range M) :
    Function.Injective (finiteLevelIndex M n) := by
  intro i j hij
  apply Fin.ext
  apply pekarOrderedOccupation_injective
  have h := congrArg (fun p : PekarFiniteOccupation M => pekarFiniteOccupationExtension M p.1) hij
  simpa only [finiteLevelIndex, pekarFiniteOccupationExtension_restrict M _ (hM i.val i.isLt),
    pekarFiniteOccupationExtension_restrict M _ (hM j.val j.isLt)] using h

private lemma residual_number_ge_one (q : (Fin 3 ⊕ ℕ) →₀ ℕ) (hq : q ≠ 0) :
    (1 : ℝ) ≤ ((q.sum (fun _ n => n) : ℕ) : ℝ) := by
  have hex : ∃ j, q j ≠ 0 := by
    by_contra h
    apply hq
    ext j
    exact not_not.mp (not_exists.mp h j)
  obtain ⟨j,hj⟩ := hex
  have hmem : j ∈ q.support := Finsupp.mem_support_iff.mpr hj
  have hsum : q j ≤ q.sum (fun _ n => n) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hnat : 1 ≤ q.sum (fun _ n => n) := (Nat.one_le_iff_ne_zero.mpr hj).trans hsum
  exact_mod_cast hnat

/-- Once the first n+1 source occupations fit in M modes, finite squeezing
has precisely their original ordered energies, with multiplicities. -/
theorem pekarTruncatedQuadratic_minmax_eq (M n : ℕ)
    (hM : ∀ k < n+1, (pekarOrderedOccupation k).support ⊆ Finset.range M) :
    SpatialVariational.minmaxValue (pekarTruncatedQuadraticForm M) (n+1) =
      pekarFiniteBogoliubovCorrection M + pekarOccupationLevel n := by
  let idx := finiteLevelIndex M n
  let x := fun i : Fin (n+1) => (finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm (idx i)
  let e := fun i : Fin (n+1) => finiteModeDilationOccupationInput (pekarFiniteModeBasis M)
    (pekarFiniteModeCoupling M) (pekarFiniteModeCoupling_lt_one M) (x i)
  have hi : Function.Injective idx := finiteLevelIndex_injective M n hM
  have hx : Function.Injective x := (finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm.injective.comp hi
  have he : LinearIndependent ℂ e := by
    let f := (pekarFiniteSqueezing M).symm.toLinearMap.comp (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain.subtype
    apply LinearIndependent.of_comp f
    have heq : f ∘ e = (occupationFockVector (pekarFiniteModeBasis M)) ∘ x := by
      funext i
      change (pekarFiniteSqueezing M).symm (e i).val = _
      rw [finiteModeDilationOccupationInput_val]
      exact (pekarFiniteSqueezing M).symm_apply_apply _
    rw [heq]
    exact (occupationFockVector_orthonormal (pekarFiniteModeBasis M)).linearIndependent.comp x hx
  apply SpatialVariational.minmaxValue_eq_of_diagonal (pekarTruncatedQuadraticForm M)
    (pekarFiniteDiagonalCoordinates M) (finiteModeDiagonalWeight (pekarFiniteModeCoupling M))
    (pekarFiniteDiagonalCoordinates_norm_hasSum M) (pekarFiniteDiagonalCoordinates_energy_hasSum M)
    (pekarFiniteBogoliubovCorrection M) (pekarFiniteDiagonalWeight_lower M) n idx e he
  · intro i p
    exact pekarFiniteDiagonalCoordinates_single M _ _ p
  · intro i
    rw [pekarFiniteDiagonalWeight_eq]
    change pekarFiniteBogoliubovCorrection M +
      pekarOccupationEnergy (pekarFiniteOccupationExtension M (fun j : Fin M => pekarOrderedOccupation i.val j.val)) +
      ((0 : (Fin 3 ⊕ ℕ) →₀ ℕ).sum (fun _ n => n) : ℝ) ≤ _
    rw [pekarFiniteOccupationExtension_restrict M _ (hM i.val i.isLt)]
    have h := pekarOccupationLevel_monotone (Nat.le_of_lt_succ i.isLt)
    simpa [pekarOccupationLevel] using add_le_add_left h (pekarFiniteBogoliubovCorrection M)
  · intro p hp
    rw [pekarFiniteDiagonalWeight_eq]
    by_cases hq : p.2 = 0
    · have hlev : pekarOccupationLevel n ≤ pekarOccupationEnergy (pekarFiniteOccupationExtension M p.1) := by
        apply pekarOccupationLevel_le_unused n _
        intro k hk hext
        apply hp ⟨k,hk⟩
        apply Prod.ext
        · funext j
          have h := congrArg (fun m : PekarOccupation => m j.val) hext
          change p.1 j = pekarOrderedOccupation k j.val
          simpa only [pekarFiniteOccupationExtension_apply] using h.symm
        · exact hq
      simpa [hq] using add_le_add_left hlev (pekarFiniteBogoliubovCorrection M)
    · have hN := residual_number_ge_one p.2 hq
      have hE := pekarOccupationEnergy_nonneg (pekarFiniteOccupationExtension M p.1)
      have hl := pekarOccupationLevel_lt_one n
      linarith

/-- The exact internal quadratic identity of the blueprint, with the vacuum at
one-based index one and the three translation modes accounted for explicitly. -/
theorem pekarQuadratic_minmax_eq (n : ℕ) :
    SpatialVariational.minmaxValue pekarQuadraticForm (n+1) =
      pekarBogoliubovCorrection + 3/2 + pekarOccupationLevel n := by
  obtain ⟨M,hM⟩ := pekarOrderedOccupation_finite_mode_cutoff (n+1)
  have heq : ∀ᶠ L in atTop,
      SpatialVariational.minmaxValue (pekarTruncatedQuadraticForm L) (n+1) =
        pekarFiniteBogoliubovCorrection L + pekarOccupationLevel n := by
    filter_upwards [eventually_ge_atTop M] with L hL
    apply pekarTruncatedQuadratic_minmax_eq
    intro k hk j hj
    exact Finset.mem_range.mpr ((Finset.mem_range.mp (hM k hk hj)).trans_le hL)
  have hc := pekarFiniteBogoliubovCorrection_tendsto.add_const (pekarOccupationLevel n)
  have hl := pekarQuadratic_minmax_tendsto (n+1) (Nat.succ_pos n)
  apply tendsto_nhds_unique hl
  apply hc.congr'
  filter_upwards [heq] with L h
  exact h.symm

/-- Semiboundedness and the manuscript's one-based quadratic variational identity.
The form carrier is literally the original D(N^(1/2)), with its ambient Fock norm. -/
theorem pekarQuadratic_variational_identity (n : ℕ) (hn : 1 ≤ n) :
    (∀ u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain,
      -(pekarQuadraticTrace / 2) * ‖u.val‖ ^ 2 ≤ SpatialVariational.energy pekarQuadraticForm u) ∧
    SpatialVariational.minmaxValue pekarQuadraticForm n =
      pekarBogoliubovCorrection + 3/2 + pekarOccupationLevel (n-1) := by
  constructor
  · intro u
    have h := pekarQuadraticForm_coercive u
    have hpos := mul_nonneg (sq_nonneg internalHessianFrequency)
      (sq_nonneg ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) u‖)
    linarith
  · convert pekarQuadratic_minmax_eq (n-1) using 1 <;> congr 1 <;> omega

end Spatial.Analysis
