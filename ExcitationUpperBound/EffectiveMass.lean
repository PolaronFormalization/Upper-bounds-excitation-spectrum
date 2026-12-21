import ExcitationUpperBound.Trial.Momentum.MomentumDressing
import ExcitationUpperBound.ExcitationEnergies

/-!
# Landau–Pekar mass

Identify the trial field by duality and take the derivative of its translation
orbit. The two definitions of the mass then use the same Gram constant.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace StrongCoupling.Pekar

/-- The Landau–Pekar mass M = (2/3) ‖∇φ‖². By rotation invariance each
of the three derivatives contributes the same squared norm. -/
def landauPekarMass : ℝ := 2 * fieldTranslationGramConstant

theorem landauPekarMass_pos : 0 < landauPekarMass :=
  mul_pos (by norm_num) fieldTranslationGramConstant_pos

end StrongCoupling.Pekar

namespace ExcitationUpperBound

open Spatial.Analysis StrongCoupling.Pekar

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The two Riesz maps have the same dual pairing on the entire field space. -/
theorem dualRieszOperator_eq :
    rieszDualSobolevOperator = StrongCoupling.Analysis.Riesz.dualSobolevOperator := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  rw [rieszDualSobolevOperator_pairing,
    StrongCoupling.Analysis.Riesz.dualSobolevOperator_pairing, rieszOperator_eq]

/-- Duality identifies the spatial field and the convolution field. -/
theorem optimalField_eq (u : SobolevWeakSpace 1) :
    pekarDensityField u = optimalField u := by
  rw [pekarDensityField, rieszRealDensityValue, dualRieszOperator_eq]
  exact (optimalField_eq_dualSobolevOperator u).symm

theorem centeredField_eq : pekarChosenField = centeredField :=
  optimalField_eq pekarCenteredMinimizer

theorem fieldTranslationDerivative_eq (j : Fin 3) :
    pekarChosenFieldSpatialGenerator j = centeredFieldTranslationDerivative j := by
  have h := pekarChosenField_translation_axis_hasDerivAt_zero j
  rw [centeredField_eq] at h
  exact h.unique (centeredField_translation_axis_hasDerivAt_zero j)

theorem fieldTranslationGramConstant_eq :
    pekarFieldTranslationGramConstant = fieldTranslationGramConstant := by
  unfold pekarFieldTranslationGramConstant fieldTranslationGramConstant
    pekarChosenFieldRealSpatialGenerator centeredFieldRealTranslationDerivative
  rw [fieldTranslationDerivative_eq]

theorem landauPekarMass_eq :
    Spatial.landauPekarMass = StrongCoupling.Pekar.landauPekarMass :=
  congrArg (fun c : ℝ => 2 * c) fieldTranslationGramConstant_eq

end ExcitationUpperBound
