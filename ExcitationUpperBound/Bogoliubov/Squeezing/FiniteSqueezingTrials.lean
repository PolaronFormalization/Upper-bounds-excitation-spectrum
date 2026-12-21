import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingBounds
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite-dimensional squeezed occupation spaces on the physical Fock carrier.

The maps take arbitrary complex coefficient vectors.  The energy identity
therefore describes the whole trial space, rather than only its basis vectors.
The one-particle basis is a parameter, so it can be the cutoff-response basis.
-/

noncomputable section
open scoped BigOperators InnerProductSpace Classical
open StrongCoupling.Oscillator

namespace Spatial.Bosons

variable {K : Type*} {M q : ℕ}

/-- A finite complex linear combination of actual occupation vectors in the number graph. -/
def finiteOccupationTrialMap (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) : (Fin q → ℂ) →ₗ[ℂ] PhononNumberFormGraph where
  toFun c := ∑ i, c i • occupationNumberGraphVector b (x i)
  map_add' c e := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- The physical finite squeezing of an entire finite occupation trial space. -/
def finiteSqueezedTrialMap (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (x : Fin q → (Fin M ⊕ K →₀ ℕ)) :
    (Fin q → ℂ) →ₗ[ℂ] PhononNumberFormGraph :=
  (finiteModeDilationGraphMap b d hd).toLinearMap.comp (finiteOccupationTrialMap b x)

theorem finiteOccupationTrialMap_embedding
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (c : Fin q → ℂ) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteOccupationTrialMap b x c) =
      ∑ i, c i • occupationFockVector b (x i) := by
  simp [finiteOccupationTrialMap, map_sum, numberDomainEmbedding_occupationNumberGraphVector]

theorem finiteSqueezedTrialMap_embedding
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (c : Fin q → ℂ) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c) =
      finiteModePhysicalDilation b d hd (∑ i, c i • occupationFockVector b (x i)) := by
  change numberDomainEmbedding (1/2) (by norm_num)
    (finiteModeDilationGraphLinear b d hd (finiteOccupationTrialMap b x c)) = _
  rw [finiteModeDilationGraph_embedding, finiteOccupationTrialMap_embedding]

private theorem orthonormal_finite_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : Fin q → E) (hv : Orthonormal ℂ v) (c : Fin q → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum c c Finset.univ]
  change (∑ i, (starRingEnd ℂ) (c i) * c i).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The ambient physical norm has exactly the Euclidean coefficient norm. -/
theorem finiteSqueezedTrialMap_norm_sq
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x) (c : Fin q → ℂ) :
    ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c)‖ ^ 2 =
      ∑ i, ‖c i‖ ^ 2 := by
  rw [finiteSqueezedTrialMap_embedding, LinearIsometryEquiv.norm_map]
  exact orthonormal_finite_sum_norm_sq _
    ((occupationFockVector_orthonormal b).comp x hx) c

theorem finiteSqueezedTrialMap_injective
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x) :
    Function.Injective (finiteSqueezedTrialMap b d hd x) := by
  intro c e h
  have he := congrArg (fun u =>
    (finiteModePhysicalDilation b d hd).symm (numberDomainEmbedding (1/2) (by norm_num) u)) h
  simp only [finiteSqueezedTrialMap_embedding, LinearIsometryEquiv.symm_apply_apply] at he
  funext i
  have hi := congrArg (inner ℂ (occupationFockVector b (x i))) he
  have hc : inner ℂ (occupationFockVector b (x i))
      (∑ j, c j • occupationFockVector b (x j)) = c i :=
    ((occupationFockVector_orthonormal b).comp x hx).inner_right_fintype c i
  have he' : inner ℂ (occupationFockVector b (x i))
      (∑ j, e j • occupationFockVector b (x j)) = e i :=
    ((occupationFockVector_orthonormal b).comp x hx).inner_right_fintype e i
  exact hc.symm.trans (hi.trans he')

/-- This is the actual dimension of the graph trial space; the embedding into
physical Fock space is injective as well. -/
theorem finiteSqueezedTrialMap_finrank
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x) :
    Module.finrank ℂ (LinearMap.range (finiteSqueezedTrialMap b d hd x)) = q := by
  rw [LinearMap.finrank_range_of_inj (finiteSqueezedTrialMap_injective b d hd x hx)]
  simp

/-- The exact diagonal compression of the finite physical oscillator form. -/
theorem finiteSqueezedTrialMap_pairing
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x)
    (c e : Fin q → ℂ) :
    finiteModeQuadraticPairing b d
      (finiteSqueezedTrialMap b d hd x c) (finiteSqueezedTrialMap b d hd x e) =
      ∑ i, (finiteModeDiagonalWeight d (finiteModeOccupationEquiv M K (x i)) : ℂ) *
        star (c i) * e i := by
  change finiteModeQuadraticPairing b d
    (finiteModeDilationGraphMap b d hd (finiteOccupationTrialMap b x c))
    (finiteModeDilationGraphMap b d hd (finiteOccupationTrialMap b x e)) = _
  simp only [finiteOccupationTrialMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    map_smul, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [finiteModeQuadraticPairing_dilated_occupation]
  have ho := orthonormal_iff_ite.mp ((occupationFockVector_orthonormal b).comp x hx)
  simp only [Function.comp_def] at ho
  simp_rw [ho]
  simp [mul_ite, mul_comm]

theorem finiteSqueezedTrialMap_energy
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x) (c : Fin q → ℂ) :
    finiteModeQuadraticEnergy b d (finiteSqueezedTrialMap b d hd x c) =
      ∑ i, finiteModeDiagonalWeight d (finiteModeOccupationEquiv M K (x i)) * ‖c i‖ ^ 2 := by
  have h := finiteSqueezedTrialMap_pairing b d hd x hx c c
  rw [finiteModeQuadraticPairing_self] at h
  simp only [mul_assoc, Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

/-- A bound on the selected occupation energies holds for every complex
linear combination in the trial space, using its ambient Fock norm. -/
theorem finiteSqueezedTrialMap_energy_le
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (hx : Function.Injective x)
    (E : ℝ) (hE : ∀ i, finiteModeDiagonalWeight d (finiteModeOccupationEquiv M K (x i)) ≤ E)
    (c : Fin q → ℂ) :
    finiteModeQuadraticEnergy b d (finiteSqueezedTrialMap b d hd x c) ≤
      E * ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c)‖ ^ 2 := by
  rw [finiteSqueezedTrialMap_energy b d hd x hx,
    finiteSqueezedTrialMap_norm_sq b d hd x hx, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hE i) (sq_nonneg _))

end Spatial.Bosons
