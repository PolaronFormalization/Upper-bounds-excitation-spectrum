import ExcitationUpperBound.Pekar.Hessian.HessianTrace
import ExcitationUpperBound.Pekar.Electron.ReducedInverseUniqueness
import ExcitationUpperBound.PekarEnergy
import StrongCoupling.Bogoliubov.Occupations

/-!
# Identification of the strong-coupling excitation energies

The field response is the Gram operator of the reduced electron resolvent.
The two constructions agree on the electron form and the Riesz coupling, so
uniqueness of the weak solution identifies the responses. Restricting to the
orthogonal complement of the translation modes then gives the same ordered
frequencies, including multiplicities. We compare the trace corrections by
their series, in which the three translation modes contribute exactly −3/2.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ExcitationUpperBound

open Spatial.Analysis
open StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily

local notation "RealFieldSpace" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

section

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Identify the two bounded Riesz maps on the dense compact test space. -/
theorem rieszOperator_eq :
    rieszSobolevOperator = StrongCoupling.Analysis.Riesz.sobolevOperator := by
  have he := (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).equalizer
    rieszSobolevOperator.continuous StrongCoupling.Analysis.Riesz.sobolevOperator.continuous
  apply ContinuousLinearMap.ext
  exact congrFun (he (funext fun φ => Lp.ext ((rieszSobolevOperator_test_ae φ).trans
    (StrongCoupling.Analysis.Riesz.sobolevOperator_test_ae φ).symm)))

private theorem centeredProduct_eq (η : RealFieldSpace) :
    Spatial.Analysis.hessianRieszProduct pekarCenteredRepresentative
        pekarCenteredRepresentative_memLp_three (Spatial.Analysis.hessianRealFieldInclusion η) =
      StrongCoupling.Pekar.hessianRieszProduct StrongCoupling.Pekar.centeredRepresentative
        StrongCoupling.Pekar.centeredRepresentative_memLp_three (StrongCoupling.Pekar.hessianRealFieldInclusion η) := by
  apply Lp.ext
  refine (Spatial.Analysis.hessianRieszProduct_ae _ _ _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (StrongCoupling.Pekar.hessianRieszProduct_ae _ _ _).symm
  rw [pekarCenteredRepresentative_eq, rieszOperator_eq]
  exact Filter.EventuallyEq.rfl

end

/-- The two electronic forms use the same gradient and potential. -/
theorem electronSesq_eq (x y : SobolevWeakSpace 1) :
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy x y =
      StrongCoupling.Pekar.electronSesq StrongCoupling.Pekar.centeredMinimizer
        StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy x y := by
  unfold pekarElectronSesq StrongCoupling.Pekar.electronSesq
  rw [pekarPotentialCLM_apply, StrongCoupling.Pekar.potentialCLM_apply, massEnergy_eq]
  rfl

/-- Uniqueness of the reduced inverse identifies the electron response. -/
theorem electronResponse_eq (η : RealFieldSpace) :
    electronResponse η = StrongCoupling.Pekar.electronResponse η := by
  rw [electronResponse_apply, centeredProduct_eq, StrongCoupling.Pekar.electronResponse_apply]
  symm
  refine pekarReducedInverseH1_unique pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae _ _ ?_ ?_
  · exact StrongCoupling.Pekar.reducedInverseH1_mem StrongCoupling.Pekar.centeredMinimizer
        StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
        StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
        StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae _
  · intro x hx
    refine (electronSesq_eq x (StrongCoupling.Pekar.electronResponse η)).trans ?_
    exact StrongCoupling.Pekar.reducedInverseH1_spec StrongCoupling.Pekar.centeredMinimizer
        StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
        StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
        StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae _ x hx

/-- Both representations give the same response K. The field Hessian is 1 − K. -/
theorem responseOperator_eq : responseOperator = StrongCoupling.Pekar.responseOperator := by
  apply ContinuousLinearMap.ext
  intro ζ
  apply ext_inner_left ℝ
  intro η
  rw [responseOperator_gram, StrongCoupling.Pekar.responseOperator_gram,
    electronResponse_eq, electronResponse_eq]
  exact congrArg Complex.re (electronSesq_eq
    (StrongCoupling.Pekar.electronResponse η) (StrongCoupling.Pekar.electronResponse ζ))

theorem hessian_eq : Spatial.Analysis.hessian = StrongCoupling.Pekar.hessian :=
  congrArg (fun T => ContinuousLinearMap.id ℝ RealFieldSpace - T) responseOperator_eq

/-- The translation subspace is characterized intrinsically as the Hessian kernel. -/
theorem translationSpace_eq : hessianTranslationSpace = StrongCoupling.Pekar.hessianTranslationSpace :=
  hessian_kernel_eq_translationSpace.symm.trans
    ((congrArg (fun T : RealFieldSpace →L[ℝ] RealFieldSpace => T.ker) hessian_eq).trans
      StrongCoupling.Pekar.hessian_kernel_eq_translationSpace)

private theorem values_eq_of_eq_restrictions
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A B : F →L[ℝ] F} {V W : Submodule ℝ F}
    [CompleteSpace V] [CompleteSpace W]
    (hA : ∀ x ∈ V, A x ∈ V) (hB : ∀ x ∈ W, B x ∈ W)
    (pa : (A.restrict hA).IsPositive) (ca : IsCompactOperator (A.restrict hA))
    (ia : Function.Injective (A.restrict hA)) (da : ¬FiniteDimensional ℝ V)
    (pb : (B.restrict hB).IsPositive) (cb : IsCompactOperator (B.restrict hB))
    (ib : Function.Injective (B.restrict hB)) (db : ¬FiniteDimensional ℝ W)
    (hop : A = B) (hdom : V = W) :
    valueSequence pa ca ia da = valueSequence pb cb ib db := by
  subst B W
  rfl

/-- Both constructions use the same ordered eigenvalue extraction on the internal space. -/
theorem internalResponseEigenvalue_eq :
    internalResponseEigenvalue = StrongCoupling.Pekar.internalResponseEigenvalue :=
  values_eq_of_eq_restrictions
    pekarInternalFieldSpace_invariant StrongCoupling.Pekar.internalFieldSpace_invariant
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective pekarInternalFieldSpace_not_finiteDimensional
    StrongCoupling.Pekar.internalResponseOperator_positive StrongCoupling.Pekar.internalResponseOperator_compact
    StrongCoupling.Pekar.internalResponseOperator_injective StrongCoupling.Pekar.internalFieldSpace_not_finiteDimensional
    responseOperator_eq (congrArg (fun V : Submodule ℝ RealFieldSpace => Vᗮ) translationSpace_eq)

theorem internalModeFrequency_eq : pekarInternalModeFrequency = StrongCoupling.Pekar.internalModeFrequency :=
  congrArg (fun κ : ℕ → ℝ => fun n => Real.sqrt (1 - κ n)) internalResponseEigenvalue_eq

/-- Equality of the quantum corrections, including the three translation modes. -/
theorem bogoliubovCorrection_eq : pekarBogoliubovCorrection = StrongCoupling.Pekar.bogoliubovCorrection := by
  rw [pekarBogoliubovCorrection_eq_series, StrongCoupling.Pekar.bogoliubovCorrection_eq_series, internalModeFrequency_eq]

end ExcitationUpperBound
