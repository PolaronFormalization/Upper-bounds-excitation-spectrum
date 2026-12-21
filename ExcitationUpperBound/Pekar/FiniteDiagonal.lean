import ExcitationUpperBound.Bogoliubov.FiniteModes
import ExcitationUpperBound.Analysis.Forms.DiagonalVariationalLevels
import ExcitationUpperBound.Bogoliubov.OccupationLevels
import Mathlib.Data.Fin.Embedding

/-! The finite squeezed coordinates directly on the original ambient-norm form domain. -/
noncomputable section
open Spatial.Bosons StrongCoupling.Oscillator
open scoped ENNReal InnerProductSpace Classical
namespace Spatial.Analysis

abbrev PekarFiniteOccupation (M : ℕ) := (Fin M → ℕ) × ((Fin 3 ⊕ ℕ) →₀ ℕ)

private def pekarFiniteInverseCoordinates (M : ℕ) : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain →ₗ[ℂ]
    FiniteModeCoordinates M ((Fin 3 ⊕ ℕ) →₀ ℕ) :=
  (finiteModeCoordinateUnitary (pekarFiniteModeBasis M)).toLinearMap.comp
    ((pekarFiniteSqueezing M).symm.toLinearMap.comp (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain.subtype)

/-- Source diagonal coordinates C_M W_M⁻¹ on the actual Nhalf domain; no new variational space. -/
def pekarFiniteDiagonalCoordinates (M : ℕ) :
    (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain →ₗ[ℂ] (PekarFiniteOccupation M → ℂ) where
  toFun u p := pekarFiniteInverseCoordinates M u p
  map_add' u v := by
    funext p
    change pekarFiniteInverseCoordinates M (u+v) p =
      pekarFiniteInverseCoordinates M u p + pekarFiniteInverseCoordinates M v p
    rw [(pekarFiniteInverseCoordinates M).map_add]
    rfl
  map_smul' a u := by
    funext p
    change pekarFiniteInverseCoordinates M (a • u) p = a * pekarFiniteInverseCoordinates M u p
    rw [(pekarFiniteInverseCoordinates M).map_smul]
    rfl

@[simp] theorem pekarFiniteDiagonalCoordinates_apply (M : ℕ)
    (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) (p : PekarFiniteOccupation M) :
    pekarFiniteDiagonalCoordinates M u p =
      finiteModeCoordinateUnitary (pekarFiniteModeBasis M) ((pekarFiniteSqueezing M).symm u.val) p := rfl

/-- Exact ambient Parseval required by the existing diagonal minmax theorem. -/
theorem pekarFiniteDiagonalCoordinates_norm_hasSum (M : ℕ) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    HasSum (fun p : PekarFiniteOccupation M => ‖pekarFiniteDiagonalCoordinates M u p‖ ^ 2) (‖u‖ ^ 2) := by
  change HasSum (fun p : PekarFiniteOccupation M => ‖pekarFiniteDiagonalCoordinates M u p‖ ^ 2) (‖u.val‖ ^ 2)
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (finiteModeCoordinateUnitary (pekarFiniteModeBasis M) ((pekarFiniteSqueezing M).symm u.val))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    pekarFiniteDiagonalCoordinates_apply] using h

/-- Exact finite squeezing series, now for b_M itself on its ambient-norm domain. -/
theorem pekarFiniteDiagonalCoordinates_energy_hasSum (M : ℕ) (u : (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain) :
    HasSum (fun p : PekarFiniteOccupation M => finiteModeDiagonalWeight (pekarFiniteModeCoupling M) p *
      ‖pekarFiniteDiagonalCoordinates M u p‖ ^ 2) (SpatialVariational.energy (pekarTruncatedQuadraticForm M) u) := by
  let v := numberHalfGraphInput (finiteModePhysicalInverseNumberInput (pekarFiniteModeBasis M)
    (pekarFiniteModeCoupling M) (pekarFiniteModeCoupling_lt_one M) u)
  have hv : numberDomainEmbedding (1/2) (by norm_num) v = (pekarFiniteSqueezing M).symm u.val := by
    rw [numberHalfGraphInput_embedding]
    rfl
  have hw : finiteModeDilationGraphMap (pekarFiniteModeBasis M) (pekarFiniteModeCoupling M)
      (pekarFiniteModeCoupling_lt_one M) v = numberFormDomainGraphMap u := by
    apply pekarQuadraticClosedData.embedding_injective
    change numberDomainEmbedding (1/2) (by norm_num)
      (finiteModeDilationGraphLinear (pekarFiniteModeBasis M) (pekarFiniteModeCoupling M)
        (pekarFiniteModeCoupling_lt_one M) v) = numberDomainEmbedding (1/2) (by norm_num) (numberFormDomainGraphMap u)
    rw [finiteModeDilationGraph_embedding, numberFormDomainGraphMap_embedding, hv]
    exact (pekarFiniteSqueezing M).apply_symm_apply u.val
  have h := finiteModeDilation_energy_hasSum (pekarFiniteModeBasis M) (pekarFiniteModeCoupling M)
    (pekarFiniteModeCoupling_lt_one M) v
  rw [hv, hw, pekarFiniteModeQuadraticEnergy_eq, ← pekarTruncatedQuadraticForm_energy M u] at h
  simpa only [pekarFiniteDiagonalCoordinates_apply] using h

/-- Genuine squeezed occupation vectors give the exact delta coefficients used for the trial space. -/
theorem pekarFiniteDiagonalCoordinates_single (M : ℕ) (m : Fin M → ℕ)
    (q : (Fin 3 ⊕ ℕ) →₀ ℕ) (p : PekarFiniteOccupation M) :
    pekarFiniteDiagonalCoordinates M
      (finiteModeDilationOccupationInput (pekarFiniteModeBasis M) (pekarFiniteModeCoupling M)
        (pekarFiniteModeCoupling_lt_one M) ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm (m,q))) p =
      if p = (m,q) then 1 else 0 := by
  rw [pekarFiniteDiagonalCoordinates_apply, finiteModeDilationOccupationInput_val]
  change finiteModeCoordinateUnitary (pekarFiniteModeBasis M)
    ((pekarFiniteSqueezing M).symm ((pekarFiniteSqueezing M)
      (occupationFockVector (pekarFiniteModeBasis M) ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm (m,q))))) p = _
  rw [LinearIsometryEquiv.symm_apply_apply, finiteModeCoordinateUnitary_occupation]
  by_cases hp : p = (m,q) <;> simp [lp.single_apply, Pi.single_apply, hp]

/-- Extend selected occupations by zero beyond the first M internal modes. -/
def pekarFiniteOccupationExtension (M : ℕ) (m : Fin M → ℕ) : PekarOccupation :=
  Finsupp.embDomain (Fin.valEmbedding : Fin M ↪ ℕ) (Finsupp.equivFunOnFinite.symm m)

@[simp] theorem pekarFiniteOccupationExtension_apply (M : ℕ) (m : Fin M → ℕ) (i : Fin M) :
    pekarFiniteOccupationExtension M m i.val = m i :=
  Finsupp.embDomain_apply_self (Fin.valEmbedding : Fin M ↪ ℕ) (Finsupp.equivFunOnFinite.symm m) i

/-- Reuse the existing embedding/comap inverse when an occupation has the source finite support. -/
theorem pekarFiniteOccupationExtension_restrict (M : ℕ) (m : PekarOccupation)
    (hm : m.support ⊆ Finset.range M) :
    pekarFiniteOccupationExtension M (fun i : Fin M => m i.val) = m := by
  have hs : (m.support : Set ℕ) ⊆ Set.range (Fin.valEmbedding : Fin M ↪ ℕ) := by
    intro n hn
    exact ⟨⟨n, Finset.mem_range.mp (hm hn)⟩, rfl⟩
  have he : Finsupp.equivFunOnFinite.symm (fun i : Fin M => m i.val) =
      Finsupp.comapDomain (Fin.valEmbedding : Fin M ↪ ℕ) m Fin.valEmbedding.injective.injOn := by
    apply Finsupp.ext
    intro i
    rfl
  unfold pekarFiniteOccupationExtension
  rw [he]
  exact Finsupp.embDomain_comapDomain hs

/-- Actual source occupation energy of the zero extension, using mathlib's finite-support sum transport. -/
theorem pekarFiniteOccupationExtension_energy (M : ℕ) (m : Fin M → ℕ) :
    pekarOccupationEnergy (pekarFiniteOccupationExtension M m) =
      ∑ i : Fin M, pekarInternalModeFrequency i.val * m i := by
  unfold pekarOccupationEnergy pekarFiniteOccupationExtension
  rw [Finsupp.sum_embDomain]
  exact Finsupp.sum_fintype _ _ (by simp)

/-- The diagonal weight is precisely the selected occupation energy plus the residual number and finite shift. -/
theorem pekarFiniteDiagonalWeight_eq (M : ℕ) (p : PekarFiniteOccupation M) :
    finiteModeDiagonalWeight (pekarFiniteModeCoupling M) p =
      pekarFiniteBogoliubovCorrection M + pekarOccupationEnergy (pekarFiniteOccupationExtension M p.1) +
        ((p.2.sum (fun _ n => n) : ℕ) : ℝ) := by
  rw [pekarFiniteOccupationExtension_energy]
  rfl

/-- The finite shift is a global lower bound, including every residual occupation. -/
theorem pekarFiniteDiagonalWeight_lower (M : ℕ) (p : PekarFiniteOccupation M) :
    pekarFiniteBogoliubovCorrection M ≤ finiteModeDiagonalWeight (pekarFiniteModeCoupling M) p := by
  rw [pekarFiniteDiagonalWeight_eq]
  have hE := pekarOccupationEnergy_nonneg (pekarFiniteOccupationExtension M p.1)
  have hN : 0 ≤ ((p.2.sum (fun _ n => n) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

end Spatial.Analysis
