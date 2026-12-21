import ExcitationUpperBound.Trial.Momentum.MomentumDressing
import ExcitationUpperBound.Trial.FieldDerivativeSobolev
import Mathlib.Tactic.Linarith

/-!
# Exact momentum of the Pekar coherent displacement

The first and second ordinary derivatives of the actual Pekar field supply
the Sobolev graph of the momentum correction and its negative imaginary
shift. Integration by parts then proves the sign and component value for
the existing Fourier-defined momentum operator, including domain membership.
-/


noncomputable section

namespace Spatial

open MeasureTheory Analysis
open scoped InnerProductSpace BigOperators

/-- The coordinate derivative of the real momentum correction, represented
by the second ordinary derivative classes of the fixed Pekar field. -/
def pekarMomentumCorrectionDerivative (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (α ^ 2 * landauPekarMass)⁻¹ •
    ∑ i : Fin 3, P i • pekarFieldOrdinaryWordL2 [j, i]

/-- The actual Sobolev graph of the real momentum correction. -/
def pekarMomentumCorrectionSobolev (α : ℝ) (P : Spatial.EuclideanSpace3) : SobolevWeakSpace 1 :=
  (((α ^ 2 * landauPekarMass)⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin 3, (P i : ℂ) • pekarFieldWordSobolev [i]

theorem pekarMomentumCorrectionSobolev_coordinate (α : ℝ) (P : Spatial.EuclideanSpace3)
    (β : SobolevMultiIndex 1) :
    (pekarMomentumCorrectionSobolev α P).val β =
      (((α ^ 2 * landauPekarMass)⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin 3, (P i : ℂ) • (pekarFieldWordSobolev [i]).val β := by
  change sobolevCoordinateCLM 1 β (pekarMomentumCorrectionSobolev α P) = _
  simp only [pekarMomentumCorrectionSobolev, map_smul, map_sum,
    sobolevCoordinateCLM_apply]

@[simp] theorem pekarMomentumCorrectionSobolev_zero (α : ℝ) (P : Spatial.EuclideanSpace3) :
    (pekarMomentumCorrectionSobolev α P).val (SobolevMultiIndex.zero 1) =
      hessianRealFieldInclusion (pekarMomentumCorrection α P) := by
  rw [pekarMomentumCorrectionSobolev_coordinate]
  simp only [pekarFieldWordSobolev_zero]
  rw [pekarMomentumCorrection, map_smul, map_sum]
  simp only [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal]

@[simp] theorem pekarMomentumCorrectionSobolev_first
    (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    (pekarMomentumCorrectionSobolev α P).val (sobolevFirstIndex j) =
      hessianRealFieldInclusion (pekarMomentumCorrectionDerivative α P j) := by
  rw [pekarMomentumCorrectionSobolev_coordinate]
  simp only [pekarFieldWordSobolev_first]
  rw [pekarMomentumCorrectionDerivative, map_smul, map_sum]
  simp only [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal]

/-- The correction has zero pairing with its own real derivative. -/
theorem pekarMomentumCorrection_self_derivative_inner_eq_zero
    (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    ⟪pekarMomentumCorrection α P, pekarMomentumCorrectionDerivative α P j⟫_ℝ = 0 := by
  have h := sobolev_derivative_inner (pekarMomentumCorrectionSobolev α P)
    (pekarMomentumCorrectionSobolev α P) j
  simp only [pekarMomentumCorrectionSobolev_zero, pekarMomentumCorrectionSobolev_first,
    hessianRealFieldInclusion_inner] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re] at hr
  have hc : ⟪pekarMomentumCorrectionDerivative α P j, pekarMomentumCorrection α P⟫_ℝ =
      ⟪pekarMomentumCorrection α P, pekarMomentumCorrectionDerivative α P j⟫_ℝ :=
    real_inner_comm _ _
  rw [hc] at hr
  linarith

/-- The mixed integration-by-parts identity used in the coherent momentum
calculation, proved on the actual field and its correction. -/
theorem pekarMomentumCorrection_mixed_derivative_pairing
    (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    ⟪pekarChosenField,
      hessianRealFieldInclusion (pekarMomentumCorrectionDerivative α P j)⟫_ℂ =
      -⟪hessianRealFieldInclusion (pekarMomentumCorrection α P),
        hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ := by
  have h := sobolev_derivative_inner (pekarFieldWordSobolev [])
    (pekarMomentumCorrectionSobolev α P) j
  simp only [pekarFieldWordSobolev_zero, pekarFieldWordSobolev_first,
    pekarMomentumCorrectionSobolev_zero, pekarMomentumCorrectionSobolev_first,
    pekarFieldOrdinaryWordL2_nil_inclusion] at h
  rw [hessianRealFieldInclusion_inner] at h
  rw [h, hessianRealFieldInclusion_inner, real_inner_comm]

/-- The Sobolev graph of the precise physical Weyl displacement. -/
def pekarCoherentDisplacementSobolev (α : ℝ) (P : Spatial.EuclideanSpace3) : SobolevWeakSpace 1 :=
  (α : ℂ) • (pekarFieldWordSobolev [] -
    Complex.I • pekarMomentumCorrectionSobolev α P)

@[simp] theorem pekarCoherentDisplacementSobolev_zero
    (α : ℝ) (P : Spatial.EuclideanSpace3) :
    (pekarCoherentDisplacementSobolev α P).val (SobolevMultiIndex.zero 1) =
      pekarCoherentDisplacement α P := by
  change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
    (pekarCoherentDisplacementSobolev α P) = _
  rw [pekarCoherentDisplacementSobolev, map_smul, map_sub, map_smul]
  simp only [sobolevCoordinateCLM_apply, pekarFieldWordSobolev_zero,
    pekarMomentumCorrectionSobolev_zero, pekarFieldOrdinaryWordL2_nil_inclusion]
  rfl

@[simp] theorem pekarCoherentDisplacementSobolev_first
    (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    (pekarCoherentDisplacementSobolev α P).val (sobolevFirstIndex j) =
      (α : ℂ) • (hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) -
        Complex.I • hessianRealFieldInclusion (pekarMomentumCorrectionDerivative α P j)) := by
  change sobolevCoordinateCLM 1 (sobolevFirstIndex j)
    (pekarCoherentDisplacementSobolev α P) = _
  rw [pekarCoherentDisplacementSobolev, map_smul, map_sub, map_smul]
  simp only [sobolevCoordinateCLM_apply, pekarFieldWordSobolev_first,
    pekarMomentumCorrectionSobolev_first]

/-- The momentum graph of the physical coherent displacement, with the
derivative and all signs made explicit. -/
theorem pekarCoherentDisplacement_momentum_graph
    (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    (pekarCoherentDisplacement α P,
      (-Complex.I) • ((α : ℂ) •
        (hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) -
          Complex.I • hessianRealFieldInclusion (pekarMomentumCorrectionDerivative α P j)))) ∈
      (momentumOperator j).graph := by
  simpa only [pekarCoherentDisplacementSobolev_zero, pekarCoherentDisplacementSobolev_first]
    using sobolev_derivative_momentum_graph (pekarCoherentDisplacementSobolev α P) j

/-- The displacement belongs to each actual one-phonon momentum domain. -/
theorem pekarCoherentDisplacement_mem_momentumDomain
    (α : ℝ) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    pekarCoherentDisplacement α P ∈ (momentumOperator j).domain := by
  obtain ⟨u, hu, _⟩ := (momentumOperator j).mem_graph_iff.mp
    (pekarCoherentDisplacement_momentum_graph α P j)
  change u.val = pekarCoherentDisplacement α P at hu
  rw [← hu]
  exact u.property

/-- The actual Fourier momentum pairing of the coherent displacement is
the prescribed physical momentum, component by component. -/
theorem pekarCoherentDisplacement_momentum
    (α : ℝ) (hα : α ≠ 0) (P : Spatial.EuclideanSpace3) (j : Fin 3) :
    ⟪pekarCoherentDisplacement α P,
      momentumOperator j
        ⟨pekarCoherentDisplacement α P, pekarCoherentDisplacement_mem_momentumDomain α P j⟩⟫_ℂ =
      (P j : ℂ) := by
  obtain ⟨u, hu, hv⟩ := (momentumOperator j).mem_graph_iff.mp
    (pekarCoherentDisplacement_momentum_graph α P j)
  have he : u =
      ⟨pekarCoherentDisplacement α P, pekarCoherentDisplacement_mem_momentumDomain α P j⟩ :=
    Subtype.ext hu
  rw [he] at hv
  rw [hv]
  have hφ : ⟪pekarChosenField,
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ = 0 := by
    rw [← pekarFieldOrdinaryWordL2_nil_inclusion, hessianRealFieldInclusion_inner,
      pekarFieldOrdinaryWord_self_derivative_inner_eq_zero [] j, Complex.ofReal_zero]
  have hη : ⟪hessianRealFieldInclusion (pekarMomentumCorrection α P),
      hessianRealFieldInclusion (pekarMomentumCorrectionDerivative α P j)⟫_ℂ = 0 := by
    rw [hessianRealFieldInclusion_inner,
      pekarMomentumCorrection_self_derivative_inner_eq_zero α P j, Complex.ofReal_zero]
  rw [pekarCoherentDisplacement, momentumDressedPekarField,
    inner_momentum_of_negative_imaginary_shift _ _ _ _ α hφ hη
      (pekarMomentumCorrection_mixed_derivative_pairing α P j),
    hessianRealFieldInclusion_inner]
  exact_mod_cast pekarMomentumCorrection_derivative_pairing α hα P j

end Spatial
