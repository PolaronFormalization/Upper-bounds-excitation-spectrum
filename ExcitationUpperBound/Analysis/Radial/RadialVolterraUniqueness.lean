import ExcitationUpperBound.Analysis.Radial.RadialVolterraStep

/-! Finite subdivision proves uniqueness for already existing regular
Volterra solutions, without an existence theorem for a singular ODE. -/
noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

lemma radialVolterra_eqOn_finite_interval (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hzero : p 0 = q 0)
    (hpe : ∀ r ∈ Icc 0 R, p r = p 0 + radialVolterraIntegral p r)
    (hqe : ∀ r ∈ Icc 0 R, q r = q 0 + radialVolterraIntegral q r) :
    EqOn p q (Icc 0 R) := by
  by_cases hR0 : R = 0
  · subst R
    intro r hr
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    simpa only [hr0] using hzero
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let L : ℝ := 1 + 2 * Real.pi * R ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (R ^ 2 * L)
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (mul_nonneg (sq_nonneg R) hL) hN
  have hN0 : 0 < N := by exact_mod_cast hNp
  have hNne : (N : ℝ) ≠ 0 := hNp.ne'
  let h : ℝ := R / N
  have hh : 0 < h := div_pos hRp hNp
  have hsmall : R * h * L < 1 := by
    have hs : (R ^ 2 * L) / N < 1 := (div_lt_one hNp).mpr hN
    convert hs using 1
    dsimp only [h]
    ring
  let x : ℕ → ℝ := fun k => (k : ℝ) * h
  have hxN : x N = R := by
    dsimp only [x, h]
    field_simp [hNne]
  have hxn (k : ℕ) : 0 ≤ x k := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hxstep (k : ℕ) : x k ≤ x (k + 1) := by
    apply mul_le_mul_of_nonneg_right _ hh.le
    exact_mod_cast Nat.le_succ k
  have hi : ∀ k : ℕ, k ≤ N → EqOn p q (Icc 0 (x k)) := by
    intro k
    induction k with
    | zero =>
        intro hk r hr
        have hr0 : r = 0 := by
          simp only [x, Nat.cast_zero, zero_mul] at hr
          exact le_antisymm hr.2 hr.1
        simpa only [hr0] using hzero
    | succ k ih =>
        intro hk
        have hkN : k ≤ N := (Nat.le_succ k).trans hk
        have hTR : x (k + 1) ≤ R := by
          rw [← hxN]
          apply mul_le_mul_of_nonneg_right _ hh.le
          exact_mod_cast hk
        have hdiff : x (k + 1) - x k = h := by
          dsimp only [x]
          push_cast
          ring
        have hsq : x (k + 1) ^ 2 ≤ R ^ 2 :=
          (sq_le_sq₀ (hxn _) hR).mpr hTR
        have hLT : 1 + 2 * Real.pi * x (k + 1) ^ 2 * B ^ 2 ≤ L := by
          have hm : 2 * Real.pi * x (k + 1) ^ 2 * B ^ 2 ≤
              2 * Real.pi * R ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg B)
          dsimp only [L]
          linarith
        have hcell : x (k + 1) * (x (k + 1) - x k) *
            (1 + 2 * Real.pi * x (k + 1) ^ 2 * B ^ 2) < 1 := by
          rw [hdiff]
          apply lt_of_le_of_lt _ hsmall
          exact mul_le_mul (mul_le_mul_of_nonneg_right hTR hh.le) hLT
            (by positivity) (mul_nonneg hR hh.le)
        apply radialVolterra_eqOn_step p q hp hq (hxn _) (hxn _) (hxstep k) hB
          (fun s hs => hb s ⟨hs.1, hs.2.trans hTR⟩) hcell (ih hkN)
        · intro r hr
          exact hpe r ⟨hr.1, hr.2.trans hTR⟩
        · intro r hr
          exact hqe r ⟨hr.1, hr.2.trans hTR⟩
  simpa only [hxN] using hi N le_rfl

/-- Equal initial values determine every already existing smooth solution
of the literal Volterra flux equation on the positive half-line. -/
theorem radialVolterra_flux_unique (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hzero : p 0 = q 0) : EqOn p q (Ici 0) := by
  intro r hr
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨Bq, hBq⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  let B : ℝ := max 0 (max Bp Bq)
  have hB : 0 ≤ B := le_max_left _ _
  have hb : ∀ s ∈ Icc 0 r, |p s| ≤ B ∧ |q s| ≤ B := by
    intro s hs
    constructor
    · have h := hBp s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left Bp Bq).trans (le_max_right 0 (max Bp Bq)))
    · have h := hBq s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right Bp Bq).trans (le_max_right 0 (max Bp Bq)))
  apply radialVolterra_eqOn_finite_interval p q hp.continuous hq.continuous hr hB hb hzero
    (fun s hs => radialVolterra_integral_equation_of_flux p hp hpf hs.1)
    (fun s hs => radialVolterra_integral_equation_of_flux q hq hqf hs.1)
  exact ⟨hr, le_rfl⟩

end Spatial.Analysis
