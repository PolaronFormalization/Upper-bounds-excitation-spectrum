import ExcitationUpperBound.Fock.OccupationNumberOperatorGraph
import ExcitationUpperBound.Fock.Number.NumberWeightedFieldMaps
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality

/-!
# Number-operator graph covariance and its mixed form pairing

All maps act on the existing maximal number graph. The coordinate
isometry transports second quantization and is identified with its
original physical action, including the original number operator.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial.Bosons

open scoped InnerProductSpace

variable {J : Type*}

def secondQuantizationNumberOperatorGraph (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson) : PhononNumberGraph ≃ₗᵢ[ℂ] PhononNumberGraph :=
  (numberOperatorGraphCoordinates.trans (secondQuantization b U)).trans
    numberOperatorGraphCoordinates.symm

theorem secondQuantizationNumberOperatorGraph_coordinates
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson)
    (u : PhononNumberGraph) :
    numberOperatorGraphCoordinates (secondQuantizationNumberOperatorGraph b U u) =
      secondQuantization b U (numberOperatorGraphCoordinates u) :=
  numberOperatorGraphCoordinates.apply_symm_apply _

theorem secondQuantizationNumberOperatorGraph_embedding
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson)
    (u : PhononNumberGraph) :
    numberDomainEmbedding 1 zero_le_one (secondQuantizationNumberOperatorGraph b U u) =
      secondQuantization b U (numberDomainEmbedding 1 zero_le_one u) := by
  apply (occupationFockHilbertBasis (unitaryImageBasis b U)).repr.injective
  apply lp.ext
  funext m
  rw [secondQuantization_coordinates]
  have h := congrArg
    (fun z => (occupationFockHilbertBasis (unitaryImageBasis b U)).repr z m)
    (secondQuantizationNumberOperatorGraph_coordinates b U u)
  rw [occupation_numberOperator_coordinate, secondQuantization_coordinates,
    occupation_numberOperator_coordinate] at h
  apply mul_left_cancel₀ _ h
  apply Complex.ofReal_ne_zero.mpr
  unfold occupationNumberOperatorWeight
  positivity

theorem numberDomainNumber_eq_coordinates_sub (u : PhononNumberGraph) :
    numberDomainNumber u =
      numberOperatorGraphCoordinates u - numberDomainEmbedding 1 zero_le_one u := rfl

theorem secondQuantizationNumberOperatorGraph_number
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson)
    (u : PhononNumberGraph) :
    numberDomainNumber (secondQuantizationNumberOperatorGraph b U u) =
      secondQuantization b U (numberDomainNumber u) := by
  simp only [numberDomainNumber_eq_coordinates_sub,
    secondQuantizationNumberOperatorGraph_coordinates,
    secondQuantizationNumberOperatorGraph_embedding, map_sub]

/-- One strong number input and one form input suffice for the mixed identity. -/
theorem numberGraph_form_pairing (u : PhononNumberGraph) (v : PhononNumberFormGraph) :
    ⟪numberHalfMap (numberGraphFormInclusion u), numberHalfMap v⟫_ℂ =
      ⟪numberDomainNumber u, numberDomainEmbedding (1 / 2) (by norm_num) v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change ⟪Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2)
      (numberHalfWeightedInput (numberGraphFormInclusion u)) n,
    Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2) (numberHalfWeightedInput v) n⟫_ℂ = _
  rw [Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1 / 2) (by norm_num),
    Spatial.Bosons.numberPower_apply Spatial.Bosons.Sector (1 / 2) (by norm_num), numberDomainNumber_apply,
    Spatial.Bosons.numberDiagonal_apply]
  have he : (numberHalfWeightedInput (numberGraphFormInclusion u)).val =
      numberDomainEmbedding 1 zero_le_one u :=
    numberGraphToFormGraph_embedding u
  rw [he]
  simp only [numberDomainEmbedding_apply, numberDomainNumberInput,
    numberHalfWeightedInput]
  change ⟪((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • u.val n),
      ((((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • v.val n)⟫_ℂ =
    ⟪(n : ℂ) • u.val n, v.val n⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    map_natCast]
  have hr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hc : (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = n := by
    exact_mod_cast hr
  rw [← mul_assoc, ← pow_two, hc]

end Spatial.Bosons
