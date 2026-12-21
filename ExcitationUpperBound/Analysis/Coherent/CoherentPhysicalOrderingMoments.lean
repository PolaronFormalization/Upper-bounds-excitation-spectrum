import ExcitationUpperBound.Analysis.Coherent.CoherentNumberIntegrability
import ExcitationUpperBound.Analysis.Coherent.CoherentFieldMoments
import ExcitationUpperBound.Analysis.Coherent.CoherentFiniteOperatorMoments

/-! Exact first and second moments on original electron-valued Fock states.
The second moment retains the literal d/alpha² ordering correction. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteModeCoherentEvaluation_electron_second_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2) *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2) *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖^2) =
      (α^2)⁻¹ * ((∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) +
        (d:ℝ)*‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2) := by
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let v (p : Fin d → ℕ) := (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y
  have hr := finiteCoherentExpansion_first_radial_resolution_scaled α hα (finiteModeHardOccupations d N) v
  have he (z : Fin d → ℂ) : (finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y =
      finiteCoherentExpansion (finiteModeHardOccupations d N) v (α • z) :=
    finiteModeCoherentEvaluation_electron_eq_finite b N α z Y hU
  simp_rw [← he] at hr
  have hN := finiteModeElectronSelectedNumberEnergy_eq_finite b N U hU
  have hM := finiteModeElectronCoefficient_cutoff_norm_sq b N Y hU
  have hm (p : Fin d → ℕ) : gaussianOccupationMass p = ((∑ j, p j : ℕ):ℝ)+(d:ℝ) := by
    simp [gaussianOccupationMass,Finset.sum_add_distrib,Nat.cast_sum]
  have hw : (∑ p ∈ finiteModeHardOccupations d N, gaussianOccupationMass p*‖v p‖^2) =
      (∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2)+(d:ℝ)*‖Y‖^2 := by
    simp_rw [hm,add_mul]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← hN,hM]
  exact ⟨hr.1,hr.2.trans (congrArg (fun r : ℝ => (α^2)⁻¹*r) hw)⟩

/-- The bounded residual multiplier can be the literal retained packet mode
multiplier. No partial-number summability hypothesis is imposed on the state. -/
theorem finiteModeCoherentEvaluation_electron_operator_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (Y : Spatial.Bosons.ElectronPhononSpace) (hY : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y = Y)
    (j : Fin d) (A : Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
        A ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
        A ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ) =
      (α:ℂ)⁻¹ * ∑ r ∈ finiteModeHardOccupations d N,
        if Function.update r j (r j+1) ∈ finiteModeHardOccupations d N then
          (Real.sqrt (r j+1:ℕ):ℂ) *
            ⟪(finiteModeElectronCoefficientCLM b r).compLpL 2 volume Y,
              A ((finiteModeElectronCoefficientCLM b (Function.update r j (r j+1))).compLpL 2 volume Y)⟫_ℂ else 0 := by
  have h := finiteCoherentExpansion_operator_first_moment_scaled α hα (finiteModeHardOccupations d N)
    (fun r => (finiteModeElectronCoefficientCLM b r).compLpL 2 volume Y) j A
  simp_rw [← finiteModeCoherentEvaluation_electron_eq_finite b N α _ Y hY] at h
  exact h

end Spatial.Analysis
