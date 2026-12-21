import ExcitationUpperBound.Analysis.Riesz.RieszCoulombComposition
import ExcitationUpperBound.Pekar.Hessian.ResponseOperator
import ExcitationUpperBound.Pekar.Field.ChosenField
import ExcitationUpperBound.Pekar.EulerPotential
import Mathlib.MeasureTheory.Function.Holder

/-!
# The actual Pekar potential as an integrable Riesz product

Multiplication by the centered Pekar electron maps the genuine L⁶ Riesz
potential into L¹. The chosen field gives exactly half the original
Coulomb potential, retaining the physical Fourier normalization.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial.Analysis

open MeasureTheory Filter
open scoped ENNReal NNReal

private theorem sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private local instance : ENNReal.HolderConjugate (6 / 5) 6 := by
  constructor
  rw [← sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

theorem pekarCenteredRepresentative_memLp_sixFifths :
    MemLp pekarCenteredRepresentative (6 / 5) (volume : Measure Spatial.EuclideanSpace3) := by
  apply (memLp_norm_iff pekarCenteredRepresentative_contDiff.continuous.aestronglyMeasurable).mp
  exact memLp_sixFifths_of_one_three
    (memLp_one_iff_integrable.mpr pekarCenteredRepresentative_integrable).norm
    pekarCenteredRepresentative_memLp_three.norm

/-- The actual product ψ I₁f in the integrable electron space. -/
def pekarRieszProductL1 :
    OnePhonon →L[ℂ] Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure Spatial.EuclideanSpace3)
    (6 / 5) 6 1) (pekarCenteredRepresentative_memLp_sixFifths.toLp
      pekarCenteredRepresentative)).comp rieszSobolevOperator

theorem pekarRieszProductL1_ae (f : OnePhonon) :
    pekarRieszProductL1 f =ᵐ[volume]
      fun x => pekarCenteredRepresentative x * rieszSobolevOperator f x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1)
    (pekarCenteredRepresentative_memLp_sixFifths.toLp pekarCenteredRepresentative)
    (rieszSobolevOperator f)
  filter_upwards [h, pekarCenteredRepresentative_memLp_sixFifths.coeFn_toLp] with x hx hψ
  change pekarRieszProductL1 f x = _ at hx ⊢
  rw [hx, hψ]
  rfl

/-- The exact physical Coulomb normalization, as an AE equality. -/
theorem pekarChosenField_riesz_potential :
    (fun x => (2 : ℂ) * rieszSobolevOperator pekarChosenField x) =ᵐ[volume]
      pekarCoulombPotential pekarCenteredMinimizer := by
  have h := rieszSobolevOperator_rieszRealDensityValue_ae
    (sobolevCoulombDensity_memLp_one pekarCenteredMinimizer)
    (sobolevCoulombDensity_memLp_three pekarCenteredMinimizer)
  change rieszSobolevOperator pekarChosenField =ᵐ[volume] _ at h
  filter_upwards [h] with x hx
  rw [hx, pekarCoulombPotential]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem pekarRieszProductL1_chosenField_ae :
    (2 : ℂ) • pekarRieszProductL1 pekarChosenField =ᵐ[volume]
      fun x => pekarCoulombPotential pekarCenteredMinimizer x *
        pekarCenteredRepresentative x := by
  filter_upwards [Lp.coeFn_smul (2 : ℂ) (pekarRieszProductL1 pekarChosenField),
    pekarRieszProductL1_ae pekarChosenField, pekarChosenField_riesz_potential]
    with x hs hx hφ
  rw [hs, Pi.smul_apply, smul_eq_mul, hx, ← hφ]
  ring

end Spatial.Analysis
