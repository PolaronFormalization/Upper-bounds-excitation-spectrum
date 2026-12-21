import ExcitationUpperBound.Pekar.Electron.ReducedInverseSquareRoot
import ExcitationUpperBound.Pekar.Hessian.HessianGramOperator

/-!
# The response factor and its exact normalization

The response factor is the actual bounded operator 2 sqrt(R) psi I₁. The
existing forcing has the opposite sign, -2 psi I₁. Its square gives the
source response Gram operator, including the factor four.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Spatial.Analysis

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : Spatial.EuclideanSpace3 → ℂ) (h3 : MemLp ψ 3 (volume : Measure Spatial.EuclideanSpace3))

/-- The actual factor 2 sqrt(R) psi I₁, with a positive factor two. The
singular Riesz multiplier occurs only inside the existing bounded product. -/
def pekarResponseFactor : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  -((pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu).comp
    (hessianElectronForcing ψ h3))

theorem pekarResponseFactor_apply (η : Spatial.OnePhonon) :
    pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 η =
      (2 : ℂ) • pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu
        (hessianRieszProduct ψ h3 η) := by
  simp [pekarResponseFactor, hessianElectronForcing]

/-- Polarized equality: the squared factor is exactly the existing source
response Gram operator, not the field Hessian I minus that operator. -/
theorem pekarResponseFactor_pairing (η ζ : Spatial.OnePhonon) :
    ⟪pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 η,
      pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ =
        ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ := by
  let S := pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu
  let F := hessianElectronForcing ψ h3
  let R := pekarReducedInverseL2 u hmass henergy r hr hpos hu
  have hs : S.IsSymmetric :=
    (pekarReducedInverseSquareRoot_isPositive u hmass henergy r hr hpos hu).isSymmetric
  have hsq (x : Spatial.OnePhonon) : S (S x) = R x :=
    DFunLike.congr_fun (pekarReducedInverseSquareRoot_comp_self u hmass henergy r hr hpos hu) x
  change ⟪-S (F η), -S (F ζ)⟫_ℂ = ⟪η, F.adjoint (R (F ζ))⟫_ℂ
  rw [inner_neg_neg, F.adjoint_inner_right]
  calc
    ⟪S (F η), S (F ζ)⟫_ℂ = ⟪F η, S (S (F ζ))⟫_ℂ := hs (F η) (S (F ζ))
    _ = ⟪F η, R (F ζ)⟫_ℂ := by rw [hsq]

theorem pekarResponseFactor_adjoint_comp_self :
    (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3).adjoint.comp
      (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3) =
        responseGramOperator u hmass henergy r hr hpos hu ψ h3 := by
  apply ContinuousLinearMap.ext
  intro ζ
  apply ext_inner_left ℂ
  intro η
  change ⟪η, (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3).adjoint
    (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 ζ)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact pekarResponseFactor_pairing u hmass henergy r hr hpos hu ψ h3 η ζ

/-- Explicit factor-four normalization in the response quadratic pairing. -/
theorem pekarResponseFactor_pairing_factor_four (η ζ : Spatial.OnePhonon) :
    ⟪pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 η,
      pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ =
      (4 : ℂ) * ⟪hessianRieszProduct ψ h3 η,
        pekarReducedInverseL2 u hmass henergy r hr hpos hu (hessianRieszProduct ψ h3 ζ)⟫_ℂ := by
  rw [pekarResponseFactor_pairing]
  change ⟪η, (hessianElectronForcing ψ h3).adjoint
    (pekarReducedInverseL2 u hmass henergy r hr hpos hu (hessianElectronForcing ψ h3 ζ))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [hessianElectronForcing, smul_apply, map_smul,
    inner_smul_left, inner_smul_right, map_neg, map_ofNat]
  ring

/-- The same factor-four normalization as an identity of bounded operators. -/
theorem pekarResponseFactor_adjoint_comp_self_factor_four :
    (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3).adjoint.comp
      (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3) =
      (4 : ℂ) • (hessianRieszProduct ψ h3).adjoint.comp
        ((pekarReducedInverseL2 u hmass henergy r hr hpos hu).comp (hessianRieszProduct ψ h3)) := by
  apply ContinuousLinearMap.ext
  intro ζ
  apply ext_inner_left ℂ
  intro η
  change ⟪η, (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3).adjoint
    (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 ζ)⟫_ℂ =
      ⟪η, (4 : ℂ) • (hessianRieszProduct ψ h3).adjoint
        (pekarReducedInverseL2 u hmass henergy r hr hpos hu (hessianRieszProduct ψ h3 ζ))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  exact pekarResponseFactor_pairing_factor_four u hmass henergy r hr hpos hu ψ h3 η ζ

theorem pekarResponseFactor_norm_sq_eq_energy (η : Spatial.OnePhonon) :
    ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 η‖ ^ 2 =
      pekarElectronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), pekarResponseFactor_pairing,
    responseGramOperator_diagonal]
  exact Complex.ofReal_re _

/-- Existing response-energy columns give square-summable columns for the
actual square-root factor. No new Hilbert–Schmidt carrier is needed. -/
theorem pekarResponseFactor_column_summable
    (h1 : Integrable ψ (volume : Measure Spatial.EuclideanSpace3))
    (h2 : MemLp ψ 2 (volume : Measure Spatial.EuclideanSpace3))
    (e : ℕ → Spatial.OnePhonon) (he : Orthonormal ℂ e) :
    Summable (fun j => ‖pekarResponseFactor u hmass henergy r hr hpos hu ψ h3 (e j)‖ ^ 2) := by
  obtain ⟨c, C, hc, hC, hco⟩ := exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  simp_rw [pekarResponseFactor_norm_sq_eq_energy]
  exact hessianElectronResponse_energy_column_summable u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc (fun h hh => (hco h ((mem_pekarElectronOrthogonal u h).mp hh)).1) e he

theorem pekarResponseFactor_isCompact
    (h1 : Integrable ψ (volume : Measure Spatial.EuclideanSpace3))
    (h2 : MemLp ψ 2 (volume : Measure Spatial.EuclideanSpace3))
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) :
    IsCompactOperator (pekarResponseFactor u hmass henergy r hr hpos hu ψ h3) :=
  isCompactOperator_of_hessian_columns e _
    (pekarResponseFactor_column_summable u hmass henergy r hr hpos hu ψ h3 h1 h2 e e.orthonormal)

end Spatial.Analysis
