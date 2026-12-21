import ExcitationUpperBound.Pekar.Hessian.HessianGramOperator
import ExcitationUpperBound.Analysis.RationalBoxComplexBasis

/-! The actual real-field Gram operator on literal L²(ℝ³;ℝ). Its
construction is J* K_C J; no reality of the complex response is assumed. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

private lemma hessian_real_inner_eq_re (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- The original source real field, not a replacement scalar carrier. -/
def realResponseGramOperator : F →L[ℝ] F :=
  hessianRealFieldInclusion.adjoint.comp
    (((responseGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ).comp
      hessianRealFieldInclusion)

lemma realResponseGramOperator_inner (η ζ : F) :
    ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ =
      (⟪hessianRealFieldInclusion η,
        responseGramOperator u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion ζ)⟫_ℂ).re := by
  change ⟪η, hessianRealFieldInclusion.adjoint
    (responseGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion ζ))⟫_ℝ = _
  rw [hessianRealFieldInclusion.adjoint_inner_right, hessian_real_inner_eq_re]

/-- This is the literal source Gram identity, with the actual energy form. -/
theorem realResponseGramOperator_pairing (η ζ : F) :
    ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ =
      (pekarElectronSesq u hmass henergy
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η))
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion ζ))).re := by
  rw [realResponseGramOperator_inner, responseGramOperator_pairing]

lemma realResponseGramOperator_diagonal (η : F) :
    ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℝ =
      pekarElectronForm u
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η)) := by
  rw [realResponseGramOperator_inner, responseGramOperator_diagonal, Complex.ofReal_re]

lemma realResponseGramOperator_symmetric (η ζ : F) :
    ⟪realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η, ζ⟫_ℝ =
      ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ := by
  calc
    _ = ⟪ζ, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℝ := real_inner_comm _ _
    _ = ⟪hessianRealFieldInclusion ζ,
        responseGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η)⟫_ℝ := by
      rw [realResponseGramOperator_inner, hessian_real_inner_eq_re]
    _ = ⟪responseGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η),
        hessianRealFieldInclusion ζ⟫_ℝ := real_inner_comm _ _
    _ = _ := by
      rw [hessian_real_inner_eq_re, realResponseGramOperator_inner]
      exact congrArg Complex.re
        (responseGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion η) (hessianRealFieldInclusion ζ))

lemma realResponseGramOperator_positive :
    (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive := by
  refine ⟨realResponseGramOperator_symmetric u hmass henergy r hr hpos hu ψ h3, ?_⟩
  intro η
  change 0 ≤ ⟪realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η, η⟫_ℝ
  rw [realResponseGramOperator_symmetric, realResponseGramOperator_diagonal]
  exact pekarElectronForm_nonneg u hmass henergy _

lemma realResponseGramOperator_selfAdjoint :
    IsSelfAdjoint (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (realResponseGramOperator_symmetric u hmass henergy r hr hpos hu ψ h3)

/-- Compactness uses the proved prescribed basis, with no basis or compactness assumption. -/
theorem isCompactOperator_realResponseGramOperator
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    IsCompactOperator (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  have hc : IsCompactOperator
      ((responseGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ) :=
    isCompactOperator_responseGramOperator u hmass henergy r hr hpos hu ψ h3 h1 h2 rationalComplexHilbertBasis
  have hp : IsCompactOperator
      (((responseGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ).comp
        hessianRealFieldInclusion) := hc.comp_clm hessianRealFieldInclusion
  exact hp.clm_comp hessianRealFieldInclusion.adjoint

end Spatial.Analysis
