import ExcitationUpperBound.Analysis.Forms.VariationalOrder
import ExcitationUpperBound.Analysis.Forms.RayleighQuotient
import ExcitationUpperBound.Variational.TrialNormBounds
import Mathlib.Tactic.Ring

/-!
# Min–max bounds from a controlled linear trial map

These are the variational deductions in Sections 7.3–7.4 of the parabolic
min–max blueprint. The target space may be a physical form domain with its
ambient Hilbert norm; completeness of that norm is not required.

The analytic estimates are hypotheses of these general helper lemmas.
Applying them to the polaron still requires the actual physical trial map
and its Gram and centered-energy estimates.
-/


namespace Spatial

open scoped InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Quadratic homogeneity extends a centered estimate on the unit source
sphere to all vectors. No sign condition on either coefficient is needed. -/
theorem trialMap_energy_bound_of_unit_bound
    (q : Spatial.Operators.AlgebraicForm F) (S : E →ₗ[ℂ] F)
    {leading error : ℝ}
    (hunit : ∀ x : E, ‖x‖ = 1 →
      SpatialVariational.energy q (S x) ≤ leading * ‖S x‖ ^ 2 + error)
    (x : E) :
    SpatialVariational.energy q (S x) ≤ leading * ‖S x‖ ^ 2 + error * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, SpatialVariational.energy]
  let u : E := (‖x‖⁻¹ : ℂ) • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  have hnx : (‖x‖ : ℂ) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have hrestore : (‖x‖ : ℂ) • u = x := by simp [u, smul_smul, hnx]
  have hrestoreS : (‖x‖ : ℂ) • S u = S x := by rw [← map_smul, hrestore]
  have hscale : SpatialVariational.energy q (S x) = ‖x‖ ^ 2 * SpatialVariational.energy q (S u) := by
    rw [← hrestoreS, SpatialVariational.energy_smul]
    simp only [Complex.norm_real, norm_norm]
  have hnorm : ‖S x‖ ^ 2 = ‖x‖ ^ 2 * ‖S u‖ ^ 2 := by
    rw [← hrestoreS, norm_smul, mul_pow]
    simp only [Complex.norm_real, norm_norm]
  have hbound := mul_le_mul_of_nonneg_left (hunit u hu) (sq_nonneg ‖x‖)
  rw [hscale, hnorm]
  nlinarith only [hbound]

/-- A centered energy estimate and a lower trial-norm bound give a
homogeneous upper form bound. The leading coefficient can have either sign. -/
theorem trialMap_energy_le_of_centered_bound
    (q : Spatial.Operators.AlgebraicForm F) (S : E →ₗ[ℂ] F)
    {c leading error : ℝ} (hc : 0 < c) (herror : 0 ≤ error)
    (hnorm : ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2)
    (henergy : ∀ x : E,
      SpatialVariational.energy q (S x) ≤ leading * ‖S x‖ ^ 2 + error * ‖x‖ ^ 2)
    (x : E) :
    SpatialVariational.energy q (S x) ≤ (leading + error / c) * ‖S x‖ ^ 2 := by
  have hsource : ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 / c :=
    (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hnorm x)
  calc
    SpatialVariational.energy q (S x) ≤
        leading * ‖S x‖ ^ 2 + error * ‖x‖ ^ 2 := henergy x
    _ ≤ leading * ‖S x‖ ^ 2 + error * (‖S x‖ ^ 2 / c) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsource herror)
    _ = (leading + error / c) * ‖S x‖ ^ 2 := by ring

/-- An injective finite-dimensional linear map with a homogeneous energy
bound supplies an admissible trial subspace of its source dimension. -/
theorem minmaxValue_le_of_injective_trialMap
    [FiniteDimensional ℂ E]
    (q : Spatial.Operators.AlgebraicForm F) (S : E →ₗ[ℂ] F)
    (hdimension : 0 < Module.finrank ℂ E)
    (hinjective : Function.Injective S)
    {lower upper : ℝ}
    (hlower : ∀ y : F, lower * ‖y‖ ^ 2 ≤ SpatialVariational.energy q y)
    (hupper : ∀ x : E, SpatialVariational.energy q (S x) ≤ upper * ‖S x‖ ^ 2) :
    SpatialVariational.minmaxValue q (Module.finrank ℂ E) ≤ upper := by
  let V : Submodule ℂ F := LinearMap.range S
  have hdimensionV : Module.finrank ℂ V = Module.finrank ℂ E :=
    LinearMap.finrank_range_of_inj hinjective
  have hV : V ∈ SpatialVariational.trialSubspaces (E := F) (Module.finrank ℂ E) :=
    ⟨inferInstance, hdimensionV⟩
  let : Nontrivial V := Module.nontrivial_of_finrank_pos
    (hdimensionV.symm ▸ hdimension)
  apply (SpatialVariational.minmaxValue_le_rayleighSup q hlower hdimension hV).trans
  apply SpatialVariational.rayleighSup_le_of_unit_bound q V
  intro y hy
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.property
  have h := hupper x
  have hnorm : ‖(y : F)‖ = 1 := hy
  simpa only [hx, hnorm, one_pow, mul_one] using h

/-- A positive lower norm estimate and a centered numerator estimate give
the finite-dimensional trial upper bound, without spectral information. -/
theorem minmaxValue_le_of_trialMap_bounds
    [FiniteDimensional ℂ E]
    (q : Spatial.Operators.AlgebraicForm F) (S : E →ₗ[ℂ] F)
    (hdimension : 0 < Module.finrank ℂ E)
    {lower c leading error : ℝ}
    (hlower : ∀ y : F, lower * ‖y‖ ^ 2 ≤ SpatialVariational.energy q y)
    (hc : 0 < c) (herror : 0 ≤ error)
    (hnorm : ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2)
    (henergy : ∀ x : E,
      SpatialVariational.energy q (S x) ≤ leading * ‖S x‖ ^ 2 + error * ‖x‖ ^ 2) :
    SpatialVariational.minmaxValue q (Module.finrank ℂ E) ≤ leading + error / c := by
  apply minmaxValue_le_of_injective_trialMap q S hdimension
    (trialMap_injective_of_norm_sq_lower_bound S hc hnorm) hlower
  exact trialMap_energy_le_of_centered_bound q S hc herror hnorm henergy

/-- The polarized Gram error determines the denominator in the min–max
bound. This is a reusable variational lemma, not the physical Gram estimate. -/
theorem minmaxValue_le_of_trialMap_gram_bound
    [FiniteDimensional ℂ E]
    (q : Spatial.Operators.AlgebraicForm F) (S : E →ₗ[ℂ] F)
    (hdimension : 0 < Module.finrank ℂ E)
    {lower c δ leading error : ℝ}
    (hlower : ∀ y : F, lower * ‖y‖ ^ 2 ≤ SpatialVariational.energy q y)
    (hgap : δ < c) (herror : 0 ≤ error)
    (hgram : ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (henergy : ∀ x : E,
      SpatialVariational.energy q (S x) ≤ leading * ‖S x‖ ^ 2 + error * ‖x‖ ^ 2) :
    SpatialVariational.minmaxValue q (Module.finrank ℂ E) ≤ leading + error / (c - δ) := by
  apply minmaxValue_le_of_trialMap_bounds q S hdimension hlower
    (sub_pos.mpr hgap) herror (fun x => (trialMap_norm_sq_bounds S c δ hgram x).1)
    henergy

/-- Unit-vector Gram and centered-energy estimates suffice for the full
min–max bound on the entire linear trial range. -/
theorem minmaxValue_le_of_unit_trial_estimates
    [FiniteDimensional ℂ E]
    (q : Spatial.Operators.AlgebraicForm F) (S : E →ₗ[ℂ] F)
    (hdimension : 0 < Module.finrank ℂ E)
    {lower c δ leading error : ℝ}
    (hlower : ∀ y : F, lower * ‖y‖ ^ 2 ≤ SpatialVariational.energy q y)
    (hgap : δ < c) (herror : 0 ≤ error)
    (hgram : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ)
    (henergy : ∀ x : E, ‖x‖ = 1 →
      SpatialVariational.energy q (S x) ≤ leading * ‖S x‖ ^ 2 + error) :
    SpatialVariational.minmaxValue q (Module.finrank ℂ E) ≤ leading + error / (c - δ) := by
  exact minmaxValue_le_of_trialMap_gram_bound q S hdimension hlower hgap herror
    (trialMap_gram_bound_of_unit_bound S c δ hgram)
    (trialMap_energy_bound_of_unit_bound q S henergy)

end Spatial
