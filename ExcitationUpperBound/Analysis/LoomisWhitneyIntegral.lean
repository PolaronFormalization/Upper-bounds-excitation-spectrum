module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The three pair-profile inequality used in the elementary Sobolev proof.
Only nonnegative Lebesgue integrals, Tonelli, and two applications of Hölder at exponent two occur.
No finiteness or joint-integrability assumption is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
  [SFinite μ] [SFinite ν] [SFinite κ]

/-- The exact two-Cauchy--Schwarz pair-profile bound, valid also when an integral is infinite. -/
theorem lintegral_loomisWhitney_three
    (A : Y × Z → ℝ≥0∞) (B : X × Z → ℝ≥0∞) (C : X × Y → ℝ≥0∞)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    (∫⁻ z, ∫⁻ y, ∫⁻ x, (A (y, z) * B (x, z) * C (x, y)) ^ (1 / 2 : ℝ) ∂μ ∂ν ∂κ) ≤
      (∫⁻ z, ∫⁻ y, A (y, z) ∂ν ∂κ) ^ (1 / 2 : ℝ) *
        (∫⁻ z, ∫⁻ x, B (x, z) ∂μ ∂κ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, ∫⁻ x, C (x, y) ∂μ ∂ν) ^ (1 / 2 : ℝ) := by
  let b (z : Z) := ∫⁻ x, B (x, z) ∂μ
  let c (y : Y) := ∫⁻ x, C (x, y) ∂μ
  have hb : Measurable b := hB.lintegral_prod_left'
  have hc : Measurable c := hC.lintegral_prod_left'
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hPow : Measurable (fun r : ℝ≥0∞ => r ^ (1 / 2 : ℝ)) :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable
  have hfirst (y : Y) (z : Z) :
      (∫⁻ x, (A (y, z) * B (x, z) * C (x, y)) ^ (1 / 2 : ℝ) ∂μ) ≤
        A (y, z) ^ (1 / 2 : ℝ) * (b z * c y) ^ (1 / 2 : ℝ) := by
    have hBx : Measurable (fun x : X => B (x, z)) :=
      hB.comp (measurable_id.prodMk measurable_const)
    have hCx : Measurable (fun x : X => C (x, y)) :=
      hC.comp (measurable_id.prodMk measurable_const)
    have hcs : (∫⁻ x, B (x, z) ^ (1 / 2 : ℝ) * C (x, y) ^ (1 / 2 : ℝ) ∂μ) ≤
        b z ^ (1 / 2 : ℝ) * c y ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_norm_pow_le hBx.aemeasurable hCx.aemeasurable hh hh (by norm_num)
    calc
      _ = A (y, z) ^ (1 / 2 : ℝ) *
          ∫⁻ x, B (x, z) ^ (1 / 2 : ℝ) * C (x, y) ^ (1 / 2 : ℝ) ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hh, mul_assoc]
        exact lintegral_const_mul (A (y, z) ^ (1 / 2 : ℝ))
          ((hPow.comp hBx).mul (hPow.comp hCx))
      _ ≤ A (y, z) ^ (1 / 2 : ℝ) * (b z ^ (1 / 2 : ℝ) * c y ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl hcs
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hh]
  have hBC : Measurable (fun p : Y × Z => b p.2 * c p.1) :=
    (hb.comp measurable_snd).mul (hc.comp measurable_fst)
  have hF : Measurable (fun p : Y × Z =>
      A p ^ (1 / 2 : ℝ) * (b p.2 * c p.1) ^ (1 / 2 : ℝ)) :=
    (hPow.comp hA).mul (hPow.comp hBC)
  have hfactor : (∫⁻ p : Y × Z, b p.2 * c p.1 ∂ν.prod κ) =
      (∫⁻ z, b z ∂κ) * (∫⁻ y, c y ∂ν) := by
    calc
      _ = ∫⁻ p : Y × Z, c p.1 * b p.2 ∂ν.prod κ := by
        apply lintegral_congr
        intro p
        exact mul_comm _ _
      _ = (∫⁻ y, c y ∂ν) * (∫⁻ z, b z ∂κ) :=
        lintegral_prod_mul hc.aemeasurable hb.aemeasurable
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫⁻ z, ∫⁻ y,
        A (y, z) ^ (1 / 2 : ℝ) * (b z * c y) ^ (1 / 2 : ℝ) ∂ν ∂κ :=
      lintegral_mono (fun z => lintegral_mono (fun y => hfirst y z))
    _ = ∫⁻ p : Y × Z,
        A p ^ (1 / 2 : ℝ) * (b p.2 * c p.1) ^ (1 / 2 : ℝ) ∂ν.prod κ :=
      (lintegral_prod_symm _ hF.aemeasurable).symm
    _ ≤ (∫⁻ p : Y × Z, A p ∂ν.prod κ) ^ (1 / 2 : ℝ) *
        (∫⁻ p : Y × Z, b p.2 * c p.1 ∂ν.prod κ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_norm_pow_le hA.aemeasurable hBC.aemeasurable hh hh (by norm_num)
    _ = _ := by
      rw [lintegral_prod_symm A hA.aemeasurable, hfactor, ENNReal.mul_rpow_of_nonneg _ _ hh]
      exact (mul_assoc _ _ _).symm

end MeasureTheory
