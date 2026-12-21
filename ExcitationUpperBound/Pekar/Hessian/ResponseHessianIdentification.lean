import ExcitationUpperBound.Pekar.Hessian.ResponseFactor
import ExcitationUpperBound.Pekar.Hessian.ResponseComplexGram

/-!
# Identification of the response factor with the Pekar Hessian

The complex response is K = A* A and the field Hessian is 1 − K.
Here A is the factor obtained from the square root of the reduced inverse.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Spatial.Analysis

local notation "RealField" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- The actual response factor at the chosen centered Pekar minimizer,
with the positive factor two of 2 sqrt(R) psi I₁. -/
def pekarCenteredResponseFactor : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarResponseFactor pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three

/-- The compact positive response operator K = A* A. -/
def pekarCenteredResponseOperator : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarCenteredResponseFactor.adjoint.comp pekarCenteredResponseFactor

/-- The field Hessian H = 1 − K, where K is the response operator. -/
def pekarCenteredFieldHessian : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  ContinuousLinearMap.id ℂ Spatial.OnePhonon - pekarCenteredResponseOperator

/-- The full complex Gram pairing on real field inputs. -/
theorem pekarCenteredResponseFactor_pairing_real (η ζ : RealField) :
    ⟪pekarCenteredResponseFactor (hessianRealFieldInclusion η),
      pekarCenteredResponseFactor (hessianRealFieldInclusion ζ)⟫_ℂ =
        (⟪η, responseOperator ζ⟫_ℝ : ℂ) := by
  unfold pekarCenteredResponseFactor
  rw [pekarResponseFactor_pairing, responseGramOperator_pairing]
  exact electronResponse_complex_gram η ζ

/-- The response factor gives exactly the source's complexified response,
including mixed real/imaginary inputs, not just its real quadratic part. -/
theorem pekarCenteredResponseFactor_adjoint_comp_self :
    pekarCenteredResponseFactor.adjoint.comp pekarCenteredResponseFactor =
      complexResponseOperator := by
  let B := pekarCenteredResponseFactor.adjoint.comp pekarCenteredResponseFactor
  have hpair (η ζ : RealField) :
      ⟪hessianRealFieldInclusion η, B (hessianRealFieldInclusion ζ)⟫_ℂ =
        (⟪η, responseOperator ζ⟫_ℝ : ℂ) := by
    change ⟪hessianRealFieldInclusion η, pekarCenteredResponseFactor.adjoint
      (pekarCenteredResponseFactor (hessianRealFieldInclusion ζ))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact pekarCenteredResponseFactor_pairing_real η ζ
  have hreal (ζ : RealField) :
      B (hessianRealFieldInclusion ζ) = hessianRealFieldInclusion (responseOperator ζ) := by
    apply ext_inner_left ℂ
    intro f
    calc
      ⟪f, B (hessianRealFieldInclusion ζ)⟫_ℂ =
          ⟪hessianRealFieldInclusion (complexFieldRealPart f) +
            Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart f),
            B (hessianRealFieldInclusion ζ)⟫_ℂ :=
        congrArg (fun v => ⟪v, B (hessianRealFieldInclusion ζ)⟫_ℂ) (complexField_decomposition f)
      _ = ⟪hessianRealFieldInclusion (complexFieldRealPart f) +
            Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart f),
            hessianRealFieldInclusion (responseOperator ζ)⟫_ℂ := by
        simp only [inner_add_left, inner_smul_left, hpair, hessianRealFieldInclusion_inner]
      _ = ⟪f, hessianRealFieldInclusion (responseOperator ζ)⟫_ℂ :=
        congrArg (fun v => ⟪v, hessianRealFieldInclusion (responseOperator ζ)⟫_ℂ)
          (complexField_decomposition f).symm
  apply ContinuousLinearMap.ext
  intro f
  change B f = complexResponseOperator f
  calc
    B f = B (hessianRealFieldInclusion (complexFieldRealPart f) +
        Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart f)) :=
      congrArg B (complexField_decomposition f)
    _ = hessianRealFieldInclusion (responseOperator (complexFieldRealPart f)) +
        Complex.I • hessianRealFieldInclusion (responseOperator (complexFieldImaginaryPart f)) := by
      rw [map_add, map_smul, hreal, hreal]
    _ = complexResponseOperator f := rfl

/-- The response D is exactly the complexification of the established real
response. The source names its real response `responseOperator`. -/
theorem pekarCenteredResponseOperator_eq_complexification :
    pekarCenteredResponseOperator = realFieldOperatorComplexification responseOperator :=
  pekarCenteredResponseFactor_adjoint_comp_self

/-- The field Hessian I-A* A equals the square of the established
field-Hessian square root. It is not the compact response A* A. -/
theorem pekarCenteredFieldHessian_eq_square :
    pekarCenteredFieldHessian =
      pekarComplexHessianSquareRoot.comp pekarComplexHessianSquareRoot := by
  change ContinuousLinearMap.id ℂ Spatial.OnePhonon -
    pekarCenteredResponseFactor.adjoint.comp pekarCenteredResponseFactor = _
  rw [pekarCenteredResponseFactor_adjoint_comp_self]
  exact pekarComplexHessianSquareRoot_sq.symm

theorem pekarCenteredResponseOperator_isPositive : pekarCenteredResponseOperator.IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self pekarCenteredResponseFactor

theorem pekarCenteredFieldHessian_isPositive : pekarCenteredFieldHessian.IsPositive := by
  rw [pekarCenteredFieldHessian_eq_square]
  have ha := pekarComplexHessianSquareRoot_positive.isSelfAdjoint.adjoint_eq
  simpa only [ha] using ContinuousLinearMap.isPositive_adjoint_comp_self pekarComplexHessianSquareRoot

theorem pekarCenteredResponseFactor_isCompact : IsCompactOperator pekarCenteredResponseFactor :=
  pekarResponseFactor_isCompact pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three pekarCenteredRepresentative_integrable
    pekarCenteredRepresentative_memLp_two rationalComplexHilbertBasis

end Spatial.Analysis
