import ExcitationUpperBound.Trial.FieldDerivativeSobolev
import ExcitationUpperBound.Trial.Momentum.MomentumDressingAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The actual Pekar momentum correction

The real derivative vectors in this file are the ordinary derivative L²
classes of the fixed convolution representative of the centered Pekar field.
Their identification with the weak derivatives and their diagonal Gram
matrix are supplied by `PekarFieldDerivativeSobolev`.

The mass is `2 G`, the correction is `(P · ∇) φ / (α² M)`, and the dressed
field uses the negative imaginary sign. These definitions use the actual
one-phonon space and field from the supplied source snapshot.
-/


noncomputable section

namespace Spatial

open MeasureTheory Analysis
open scoped InnerProductSpace BigOperators

/-- The effective mass determined by the three translation derivatives of
the Pekar field. -/
def landauPekarMass : ℝ := 2 * pekarFieldTranslationGramConstant

theorem landauPekarMass_pos : 0 < landauPekarMass :=
  mul_pos (by norm_num : (0 : ℝ) < 2) pekarFieldTranslationGramConstant_pos

/-- The coefficient of the leading overlap Gaussian, equal to `M/4`. -/
def pekarGaussianCoefficient : ℝ := landauPekarMass / 4

theorem pekarGaussianCoefficient_pos : 0 < pekarGaussianCoefficient :=
  div_pos landauPekarMass_pos (by norm_num : (0 : ℝ) < 4)

/-- The Gaussian coefficient is half the coordinate derivative Gram
constant, as required by the vacuum Weyl factor. -/
theorem pekarGaussianCoefficient_eq_half_derivativeGram :
    pekarGaussianCoefficient = pekarFieldTranslationGramConstant / 2 := by
  unfold pekarGaussianCoefficient landauPekarMass
  ring

/-- The mass agrees exactly with `(2/3) ‖∇φ‖²`. -/
theorem landauPekarMass_eq_derivative_norm_sum :
    landauPekarMass =
      (2 / 3 : ℝ) * ∑ j : Fin 3, ‖pekarFieldOrdinaryWordL2 [j]‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, pekarFieldDerivative_gram,
    ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  unfold landauPekarMass
  ring

/-- The real part of the momentum correction before multiplication by `-i`.
Its derivatives are literal ordinary derivatives, with no translation sign
left implicit. -/
def pekarMomentumCorrection (α : ℝ) (P : Spatial.EuclideanSpace3) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (α ^ 2 * landauPekarMass)⁻¹ •
    ∑ j : Fin 3, P j • pekarFieldOrdinaryWordL2 [j]

/-- The momentum-dependent field `φ - i ηP`. -/
def momentumDressedPekarField (α : ℝ) (P : Spatial.EuclideanSpace3) : OnePhonon :=
  pekarChosenField - Complex.I • hessianRealFieldInclusion (pekarMomentumCorrection α P)

/-- The displacement used in the physical Weyl operator. -/
def pekarCoherentDisplacement (α : ℝ) (P : Spatial.EuclideanSpace3) : OnePhonon :=
  (α : ℂ) • momentumDressedPekarField α P

/-- The exact normalization of the real momentum correction. -/
theorem pekarMomentumCorrection_norm_sq (α : ℝ) (hα : α ≠ 0)
    (P : Spatial.EuclideanSpace3) :
    ‖pekarMomentumCorrection α P‖ ^ 2 =
      ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) := by
  unfold pekarMomentumCorrection landauPekarMass
  exact scaled_derivative_combination_norm_sq
    (fun j : Fin 3 => pekarFieldOrdinaryWordL2 [j])
    pekarFieldTranslationGramConstant α pekarFieldDerivative_gram
    (ne_of_gt pekarFieldTranslationGramConstant_pos) hα P

/-- The correction extracts each physical momentum component after the
factor `2 α²` from the sesquilinear expansion. -/
theorem pekarMomentumCorrection_derivative_pairing (α : ℝ) (hα : α ≠ 0)
    (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    2 * α ^ 2 * ⟪pekarMomentumCorrection α P,
      pekarFieldOrdinaryWordL2 [j]⟫_ℝ = P j := by
  rw [pekarMomentumCorrection, real_inner_smul_left,
    inner_sum_smul_of_diagonal_gram
      (fun j : Fin 3 => pekarFieldOrdinaryWordL2 [j])
      pekarFieldTranslationGramConstant pekarFieldDerivative_gram]
  unfold landauPekarMass
  have hG : pekarFieldTranslationGramConstant ≠ 0 :=
    ne_of_gt pekarFieldTranslationGramConstant_pos
  field_simp

/-- The physical field and the real momentum correction have real complex
inner product, without any pointwise representative choices in the claim. -/
theorem pekarMomentumCorrection_inner_im (α : ℝ) (P : Spatial.EuclideanSpace3) :
    (⟪pekarChosenField,
      hessianRealFieldInclusion (pekarMomentumCorrection α P)⟫_ℂ).im = 0 := by
  rw [← pekarFieldOrdinaryWordL2_nil_inclusion, hessianRealFieldInclusion_inner]
  exact Complex.ofReal_im _

/-- The imaginary momentum shift adds precisely the parabolic correction
to the squared norm of the fixed Pekar field. -/
theorem momentumDressedPekarField_norm_sq (α : ℝ) (hα : α ≠ 0)
    (P : Spatial.EuclideanSpace3) :
    ‖momentumDressedPekarField α P‖ ^ 2 =
      ‖pekarChosenField‖ ^ 2 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) := by
  rw [momentumDressedPekarField,
    norm_sq_negative_imaginary_shift _ _ (pekarMomentumCorrection_inner_im α P),
    norm_hessianRealFieldInclusion, pekarMomentumCorrection_norm_sq α hα P]

/-- The exact completed Pekar energy of the displaced field contains the
parabolic kinetic term with the required coefficient. -/
theorem momentumDressedPekarField_joint_energy (α : ℝ) (hα : α ≠ 0)
    (P : Spatial.EuclideanSpace3) :
    pekarJointEnergy pekarCenteredMinimizer (momentumDressedPekarField α P) =
      pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) := by
  rw [pekarJointEnergy_square, pekarCenteredMinimizer_energy]
  have hshift : momentumDressedPekarField α P - pekarDensityField pekarCenteredMinimizer =
      -(Complex.I • hessianRealFieldInclusion (pekarMomentumCorrection α P)) := by
    change (pekarChosenField -
      Complex.I • hessianRealFieldInclusion (pekarMomentumCorrection α P)) - pekarChosenField = _
    abel
  rw [hshift, norm_neg, norm_smul, Complex.norm_I, one_mul,
    norm_hessianRealFieldInclusion, pekarMomentumCorrection_norm_sq α hα P]

end Spatial
