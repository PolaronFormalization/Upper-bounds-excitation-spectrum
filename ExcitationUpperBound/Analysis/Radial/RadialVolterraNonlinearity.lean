import ExcitationUpperBound.Analysis.Radial.RadialVolterraContinuity

/-! The exact finite-interval Lipschitz estimate used in the blueprint's
initial Volterra contraction. Constants are derived from the actual kernel. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def radialVolterraNonlinearity (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialVolterraPotential q r - 1) * q r

lemma radialVolterraNonlinearity_continuousOn (q : ℝ → ℝ) (hq : Continuous q) :
    ContinuousOn (radialVolterraNonlinearity q) (Ici 0) :=
  ((radialVolterraPotential_continuousOn q hq).sub continuousOn_const).mul hq.continuousOn

lemma abs_radialVolterraNonlinearity_sub_le (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B D : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |radialVolterraNonlinearity p r - radialVolterraNonlinearity q r| ≤
      (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D := by
  have hs : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hr.1 hR).mpr hr.2
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 R := fun s h => ⟨h.1, h.2.trans hr.2⟩
  have hWq : radialVolterraPotential q r ≤ (2 * Real.pi / 3) * R ^ 2 * B ^ 2 := by
    calc
      _ ≤ (2 * Real.pi / 3) * r ^ 2 * B ^ 2 :=
        radialVolterraPotential_le q hq hr.1 hB (fun s h => (hb s (hsub h)).2)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) (sq_nonneg B)
  have hWd : |radialVolterraPotential p r - radialVolterraPotential q r| ≤
      (4 * Real.pi / 3) * R ^ 2 * B * D := by
    calc
      _ ≤ (4 * Real.pi / 3) * r ^ 2 * B * D :=
        abs_radialVolterraPotential_sub_le p q hp hq hr.1 hB hD
          (fun s h => hb s (hsub h)) (fun s h => hd s (hsub h))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (by positivity)) hB) hD
  have hW1 : |radialVolterraPotential q r - 1| ≤
      (2 * Real.pi / 3) * R ^ 2 * B ^ 2 + 1 := by
    have hW0 := radialVolterraPotential_nonneg q hr.1
    have hC : 0 ≤ (2 * Real.pi / 3) * R ^ 2 * B ^ 2 := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  have he : radialVolterraNonlinearity p r - radialVolterraNonlinearity q r =
      (radialVolterraPotential p r - radialVolterraPotential q r) * p r +
        (radialVolterraPotential q r - 1) * (p r - q r) := by
    unfold radialVolterraNonlinearity
    ring
  rw [he]
  calc
    _ ≤ |(radialVolterraPotential p r - radialVolterraPotential q r) * p r| +
        |(radialVolterraPotential q r - 1) * (p r - q r)| := abs_add_le _ _
    _ ≤ ((4 * Real.pi / 3) * R ^ 2 * B * D) * B +
        ((2 * Real.pi / 3) * R ^ 2 * B ^ 2 + 1) * D := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul hWd (hb r hr).1 (abs_nonneg _) (by positivity))
        (mul_le_mul hW1 (hd r hr) (abs_nonneg _) (by positivity))
    _ = _ := by ring

end Spatial.Analysis
