import ExcitationUpperBound.Analysis.Coherent.CoherentJointProbability

/-! The finite coherent radial moment needed for the field second moment and
Pekar-energy integrability, with the exact alpha scaling. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The finite first radial moment; no orthogonality of residual coefficients is required. -/
theorem finiteCoherentExpansion_first_radial_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2) =
        (α^2)⁻¹ * ∑ h ∈ F, gaussianOccupationMass h * ‖v h‖^2 := by
  let f (w : Fin d → ℂ) : ℝ := (∑ j, ‖w j‖^2)*‖finiteCoherentExpansion F v w‖^2
  let g (z : Fin d → ℂ) : ℝ := (∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2
  have hA : α^2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hb : Integrable f volume ∧ (∫ w : Fin d → ℂ, f w) =
      Real.pi^d * ∑ h ∈ F, gaussianOccupationMass h * ‖v h‖^2 := by
    simpa only [pow_one,Finset.prod_range_succ,Finset.prod_range_zero,zero_add,
      mul_one,one_mul,Nat.cast_zero,add_zero] using finiteCoherentExpansion_radial_moments 1 F v
  have hs (z : Fin d → ℂ) : (∑ j, ‖(α • z) j‖^2) = α^2 * (∑ j, ‖z j‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
  have he (z : Fin d → ℂ) : f (α • z) = α^2 * g z := by
    change (∑ j, ‖(α • z) j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2 =
      α^2*((∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2)
    rw [hs,mul_assoc]
  have hi := (integrable_comp_smul_iff volume f hα.ne').mpr hb.1
  have hg : Integrable g volume := by
    have hh := hi.const_mul (α^2)⁻¹
    convert hh using 1
    funext z
    rw [he,← mul_assoc,inv_mul_cancel₀ hA,one_mul]
  refine ⟨hg,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  have hres : (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) =
      ∑ h ∈ F, gaussianOccupationMass h * ‖v h‖^2 := by
    rw [hdil,hb.2,div_pow,pow_mul]
    have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
    have ha : (α^2)^d ≠ 0 := pow_ne_zero d hA
    field_simp
  simp_rw [he] at hres
  rw [integral_const_mul] at hres
  calc
    _ = (α^2)⁻¹ * ((α^2/Real.pi)^d * (α^2 * ∫ z : Fin d → ℂ, g z)) := by
      field_simp
      <;> ring
    _ = _ := by rw [hres]

theorem finiteCoherentExpansion_operator_first_radial_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (A : E →L[ℂ] S) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)*‖A (finiteCoherentExpansion F v (α • z))‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2)*‖A (finiteCoherentExpansion F v (α • z))‖^2) =
        (α^2)⁻¹ * ∑ h ∈ F, gaussianOccupationMass h * ‖A (v h)‖^2 := by
  simp_rw [map_finiteCoherentExpansion]
  exact finiteCoherentExpansion_first_radial_resolution_scaled α hα F (fun h => A (v h))

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The literal occupation mass in the finite Gaussian formula is at most N+d. -/
theorem gaussianOccupationMass_le_of_hard_occupation (N : ℕ) (h : Fin d → ℕ)
    (hh : h ∈ finiteModeHardOccupations d N) : gaussianOccupationMass h ≤ (N:ℝ)+d := by
  have hn := (mem_finiteModeHardOccupations N h).mp hh
  have he : gaussianOccupationMass h = (∑ j : Fin d, (h j:ℝ)) + (d:ℝ) := by
    simp [gaussianOccupationMass,Finset.sum_add_distrib]
  have hc : (∑ j : Fin d, (h j:ℝ)) ≤ (N:ℝ) := by exact_mod_cast hn
  rw [he]
  linarith

end Spatial.Analysis
