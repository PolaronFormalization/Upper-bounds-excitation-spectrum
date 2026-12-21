import ExcitationUpperBound.ExcitationEnergies
import ExcitationUpperBound.Pekar.Hessian.ResponseHessianIdentification

/-!
# The complex field Hessian

The trial states use the reduced-resolvent factor A on the complex
one-phonon space. Its Gram operator is the complexification of K, so the
field Hessian used in the trial calculation is the shared operator 1 − K.
-/

set_option autoImplicit false

namespace ExcitationUpperBound

open Spatial.Analysis

/-- Identify the complex Gram operator with the shared response K. -/
theorem complexResponseOperator_eq :
    pekarCenteredResponseOperator = StrongCoupling.Pekar.complexResponseOperator := by
  rw [pekarCenteredResponseOperator_eq_complexification, responseOperator_eq]
  rfl

/-- The complex field Hessian is 1 − K in both representations. -/
theorem complexHessian_eq :
    pekarCenteredFieldHessian = StrongCoupling.Pekar.complexHessian :=
  congrArg (fun T => ContinuousLinearMap.id ℂ Spatial.OnePhonon - T)
    complexResponseOperator_eq

/-- The diagonal multiplier in the trial calculation is a square root of
the shared complex Hessian. -/
theorem complexHessianSquareRoot_sq :
    pekarComplexHessianSquareRoot.comp pekarComplexHessianSquareRoot =
      StrongCoupling.Pekar.complexHessian :=
  pekarCenteredFieldHessian_eq_square.symm.trans complexHessian_eq

end ExcitationUpperBound
