import ExcitationUpperBound.Pekar.Hessian.HessianProjectionCompactness
import ExcitationUpperBound.Pekar.Electron.ReducedElectronProperties

/-! The response Gram operator from the original forcing and reduced
inverse. Its representation, positivity and compactness are derived. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- The actual source forcing −2ψ I₁η, on the original L² carrier. -/
def hessianElectronForcing (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E)) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := (-2 : ℂ) • hessianRieszProduct ψ h3

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- The literal bounded Gram operator F* R F. -/
def responseGramOperator : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (hessianElectronForcing ψ h3).adjoint.comp
    ((pekarReducedInverseL2 u hmass henergy r hr hpos hu).comp (hessianElectronForcing ψ h3))

/-- Its defining Gram identity uses the original electron form and response. -/
theorem responseGramOperator_pairing (η ζ : Spatial.OnePhonon) :
    ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ =
      pekarElectronSesq u hmass henergy
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η)
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 ζ) := by
  let F := hessianElectronForcing ψ h3
  let R := pekarReducedInverseL2 u hmass henergy r hr hpos hu
  calc
    _ = ⟪F η, R (F ζ)⟫_ℂ := F.adjoint_inner_right η (R (F ζ))
    _ = ⟪R (F η), F ζ⟫_ℂ :=
      (pekarReducedInverseL2_hermitian u hmass henergy r hr hpos hu (F η) (F ζ)).symm
    _ = _ := by
      have hs := pekarReducedInverseH1_spec u hmass henergy r hr hpos hu (F ζ)
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η)
        (hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 η)
      exact hs.symm

lemma responseGramOperator_diagonal (η : Spatial.OnePhonon) :
    ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℂ =
      (pekarElectronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) : ℂ) := by
  rw [responseGramOperator_pairing, pekarElectronSesq_self]

lemma responseGramOperator_hermitian (η ζ : Spatial.OnePhonon) :
    ⟪responseGramOperator u hmass henergy r hr hpos hu ψ h3 η, ζ⟫_ℂ =
      ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ := by
  calc
    _ = star ⟪ζ, responseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℂ :=
      (inner_conj_symm _ _).symm
    _ = _ := by
      rw [responseGramOperator_pairing, responseGramOperator_pairing]
      exact pekarElectronSesq_conj_symm u hmass henergy _ _

lemma responseGramOperator_positive :
    (responseGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive := by
  refine ⟨responseGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3, ?_⟩
  intro η
  change 0 ≤ (⟪responseGramOperator u hmass henergy r hr hpos hu ψ h3 η, η⟫_ℂ).re
  rw [responseGramOperator_hermitian, responseGramOperator_diagonal, Complex.ofReal_re]
  exact pekarElectronForm_nonneg u hmass henergy _

lemma responseGramOperator_selfAdjoint :
    IsSelfAdjoint (responseGramOperator u hmass henergy r hr hpos hu ψ h3) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (responseGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3)

/-- The original H¹ response, followed by a bounded map, gives exactly K. -/
lemma responseGramOperator_factorization :
    responseGramOperator u hmass henergy r hr hpos hu ψ h3 =
      ((hessianElectronForcing ψ h3).adjoint.comp
        (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))).comp
          (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) := by
  apply ContinuousLinearMap.ext
  intro η
  rfl

/-- Compactness follows from the actual response approximants. The basis is
an explicit argument here, not a postulated real-field basis. -/
theorem isCompactOperator_responseGramOperator
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) :
    IsCompactOperator (responseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  rw [responseGramOperator_factorization]
  let L : SobolevWeakSpace 1 →L[ℂ] Spatial.OnePhonon :=
    (hessianElectronForcing ψ h3).adjoint.comp
      (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))
  have ht : IsCompactOperator (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) :=
    isCompactOperator_hessianElectronResponse (u := u) (hmass := hmass) (henergy := henergy)
      (r := r) (hr := hr) (hpos := hpos) (hu := hu) (ψ := ψ)
      (h1 := h1) (h2 := h2) (h3 := h3) (e := e)
  exact ht.clm_comp L

end Spatial.Analysis
