import ExcitationUpperBound.ComplexHessian
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponse
import ExcitationUpperBound.Bogoliubov.OccupationLevels
import ExcitationUpperBound.EffectiveMass
import ExcitationUpperBound.Fiber.Comparison

/-! Inspect the normalization, the zero modes and the shared excitation energies. -/

#check ExcitationUpperBound.fiberHamiltonianForm_eq_pullback
#check ExcitationUpperBound.minmaxValue_eq_fiberLevel
#check ExcitationUpperBound.massEnergy_eq
#check ExcitationUpperBound.landauPekarMass_eq

section

open Spatial.Analysis

example : hessian = ContinuousLinearMap.id ℝ _ - responseOperator := rfl
example : hessian.IsPositive := hessian_positive
example : hessian.ker = hessianTranslationSpace := hessian_kernel_eq_translationSpace
example : hessian = StrongCoupling.Pekar.hessian := ExcitationUpperBound.hessian_eq

example : pekarCenteredFieldHessian = ContinuousLinearMap.id ℂ _ - pekarCenteredResponseOperator := rfl
example : pekarCenteredFieldHessian = StrongCoupling.Pekar.complexHessian :=
  ExcitationUpperBound.complexHessian_eq

example (L : ℝ) :
    pekarCutoffFieldHessian L = ContinuousLinearMap.id ℂ _ - cutoffFullResponse L := rfl

example (L : ℝ) (j : Fin 3) :
    pekarCutoffFieldHessian L (pekarHessianComplexBasis (Sum.inl j)) = 0 :=
  cutoffFieldHessian_translation L j

example (n : ℕ) :
    pekarOccupationLevel n = StrongCoupling.Bogoliubov.occupationLevel n :=
  ExcitationUpperBound.occupationLevel_eq n

end

#check Spatial.Analysis.hessian_realBasis
#check ExcitationUpperBound.internalModeFrequency_eq
#check ExcitationUpperBound.bogoliubovCorrection_eq
#check StrongCoupling.Pekar.bogoliubovCorrection_eq_series
