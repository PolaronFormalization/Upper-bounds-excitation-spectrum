import ExcitationUpperBound.Analysis.Radial.RadialVolterraContinuation

/-! One finite continuation cell for the actual Volterra integral equation. -/
noncomputable section
open Set
namespace Spatial.Analysis

/-- Equality on an old prefix extends across a short enough additional cell.
All bounds refer to the same finite interval, not to an assumed ODE theorem. -/
theorem radialVolterra_eqOn_step (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    {R a B : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (haR : a ≤ R) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hc : R * (R - a) * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) < 1)
    (hpast : EqOn p q (Icc 0 a))
    (hpe : ∀ r ∈ Icc 0 R, p r = p 0 + radialVolterraIntegral p r)
    (hqe : ∀ r ∈ Icc 0 R, q r = q 0 + radialVolterraIntegral q r) :
    EqOn p q (Icc 0 R) := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, by simp [hR]⟩ (hp.sub hq).abs.continuousOn
  let D : ℝ := |p t - q t|
  have hD : 0 ≤ D := abs_nonneg _
  have hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D := fun s hs => hmax hs
  have hzero : p 0 = q 0 := hpast ⟨le_rfl, ha⟩
  have hDz : D = 0 := by
    by_cases hta : t ≤ a
    · have he := hpast ⟨ht.1, hta⟩
      simp only [D, he, sub_self, abs_zero]
    · have hat : a ≤ t := (lt_of_not_ge hta).le
      have hi := abs_radialVolterraIntegral_sub_le_of_prefix p q hp hq hR ha hat ht.2
        hB hD hb hd hpast
      have he : p t - q t = radialVolterraIntegral p t - radialVolterraIntegral q t := by
        rw [hpe t ht, hqe t ht, hzero]
        ring
      have hcoef : 0 ≤ R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D := by positivity
      have hDb : D ≤ (R * (R - a) * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)) * D := by
        calc
          D = |radialVolterraIntegral p t - radialVolterraIntegral q t| := congrArg abs he
          _ ≤ R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D * (t - a) := hi
          _ ≤ R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D * (R - a) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hcoef
          _ = _ := by ring
      nlinarith
  intro s hs
  have hh : |p s - q s| = 0 := le_antisymm ((hd s hs).trans_eq hDz) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hh)

end Spatial.Analysis
