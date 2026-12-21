import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeDilationEquivalence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Bounds for finite squeezing which do not depend on the number of modes.

The product graph estimate in the original finite-mode construction controls
the number form only.  This module reduces its product constant to a gap and
a finite response trace.  No higher number moment is asserted here.
-/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace Spatial.Bosons

/-- The positive oscillator frequency for a response eigenvalue. -/
def responseFrequency (d : ℝ) : ℝ := Real.sqrt (1 - d)

/-- The coefficient of the unsqueezed vacuum excess over the oscillator ground energy. -/
def squeezingVacuumExcess (d : ℝ) : ℝ := (1 - responseFrequency d) ^ 2 / 4

theorem responseFrequency_pos {d : ℝ} (hd : d < 1) :
    0 < responseFrequency d := Real.sqrt_pos.2 (sub_pos.mpr hd)

theorem responseFrequency_sq {d : ℝ} (hd : d ≤ 1) :
    responseFrequency d ^ 2 = 1 - d := Real.sq_sqrt (sub_nonneg.mpr hd)

theorem responseFrequency_le_one {d : ℝ} (hd : 0 ≤ d) :
    responseFrequency d ≤ 1 := by
  unfold responseFrequency
  exact (Real.sqrt_le_one).2 (by linarith)

theorem responseFrequency_inverse_bound {d β : ℝ} (hβ : 0 < β)
    (hd : 0 ≤ d) (hgap : β ≤ 1 - d) :
    (responseFrequency d)⁻¹ ≤ 1 + d / β := by
  have hd1 : d < 1 := by linarith
  have hν := responseFrequency_pos hd1
  have hsq := responseFrequency_sq hd1.le
  have hden : β ≤ responseFrequency d * (1 + responseFrequency d) := by
    nlinarith
  have hid : (responseFrequency d)⁻¹ =
      1 + d / (responseFrequency d * (1 + responseFrequency d)) := by
    field_simp
    nlinarith
  rw [hid]
  linarith [div_le_div_of_nonneg_left hd hβ hden]

/-- A single-mode graph constant has an exponential bound using only its gap. -/
theorem finiteSqueezing_single_graph_constant_le {d β : ℝ} (hβ : 0 < β)
    (hd : 0 ≤ d) (hgap : β ≤ 1 - d) :
    max 1 (max (Real.sqrt (1 - d)) (Real.sqrt (1 - d))⁻¹) ≤
      Real.exp (d / β) := by
  have hd1 : d < 1 := by linarith
  have hν := responseFrequency_pos hd1
  have hν1 := responseFrequency_le_one hd
  have hinv : 1 ≤ (responseFrequency d)⁻¹ := by
    exact (one_le_inv₀ hν).2 hν1
  change max 1 (max (responseFrequency d) (responseFrequency d)⁻¹) ≤ _
  rw [max_eq_right (hν1.trans hinv), max_eq_right hinv]
  linarith [responseFrequency_inverse_bound hβ hd hgap, Real.add_one_le_exp (d / β)]

/-- The product bound depends on the response trace, not the number of squeezed modes. -/
theorem finiteSqueezing_graph_constant_le {M : ℕ} (d : Fin M → ℝ) {β T : ℝ}
    (hβ : 0 < β) (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1 - d i)
    (htrace : ∑ i, d i ≤ T) :
    (∏ i, max 1 (max (Real.sqrt (1 - d i)) (Real.sqrt (1 - d i))⁻¹)) ≤
      Real.exp (T / β) := by
  calc
    _ ≤ ∏ i, Real.exp (d i / β) := by
      exact Finset.prod_le_prod₀ (fun i _ => le_trans zero_le_one (le_max_left _ _))
        (fun i _ => finiteSqueezing_single_graph_constant_le hβ (hd i) (hgap i))
    _ = Real.exp ((∑ i, d i) / β) := by
      rw [← Real.exp_sum, Finset.sum_div]
    _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right htrace hβ.le)

/-- The actual physical finite squeezing map preserves the number graph with
a uniform constant determined only by the frequency gap and response trace. -/
theorem finiteSqueezing_number_graph_bound {K : Type*} {M : ℕ}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T : ℝ} (hβ : 0 < β)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1 - d i)
    (htrace : ∑ i, d i ≤ T) (u : PhononNumberFormGraph) :
    ‖finiteModeDilationGraphMap b d hd1 u‖ ^ 2 ≤ Real.exp (T / β) * ‖u‖ ^ 2 := by
  exact (finiteModeDilationGraph_norm_sq_le b d hd1 u).trans
    (mul_le_mul_of_nonneg_right (finiteSqueezing_graph_constant_le d hβ hd hgap htrace)
      (sq_nonneg ‖u‖))

theorem squeezingVacuumExcess_nonneg (d : ℝ) : 0 ≤ squeezingVacuumExcess d := by
  unfold squeezingVacuumExcess
  positivity

theorem squeezingVacuumExcess_identity {d : ℝ} (hd : d ≤ 1) :
    -d / 4 = (responseFrequency d - 1) / 2 + squeezingVacuumExcess d := by
  have hsq := responseFrequency_sq hd
  unfold squeezingVacuumExcess
  nlinarith

theorem squeezingVacuumExcess_le_quarter_square {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    squeezingVacuumExcess d ≤ d ^ 2 / 4 := by
  have hν : 0 ≤ responseFrequency d := Real.sqrt_nonneg _
  have hν1 := responseFrequency_le_one hd
  have hsq := responseFrequency_sq hd1
  have hlin : 1 - responseFrequency d ≤ d := by nlinarith
  unfold squeezingVacuumExcess
  nlinarith

theorem squeezingVacuumExcess_le_quarter {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    squeezingVacuumExcess d ≤ d / 4 := by
  have h := squeezingVacuumExcess_le_quarter_square hd hd1
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]

end Spatial.Bosons
