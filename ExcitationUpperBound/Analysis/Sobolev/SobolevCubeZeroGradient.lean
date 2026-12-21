import ExcitationUpperBound.Analysis.Sobolev.SobolevCubePoincare

/-! Exact cube constancy from the verified Poincaré estimate, on the original H¹ graph. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- Vanishing actual restricted weak derivatives force the actual zeroth
representative to equal its ordinary cube mean almost everywhere. -/
theorem sobolev_cube_constant_of_zero_gradient (g : SobolevWeakSpace 1)
    (a b : ℝ) (hab : a < b)
    (hd : ∀ j : Fin 3, LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (coordinateCube a b) (g.val (sobolevFirstIndex j)) = 0) :
    ∃ c : ℂ, g.val (SobolevMultiIndex.zero 1) =ᵐ[volume.restrict (coordinateCube a b)]
      (fun _ => c) := by
  let μ : Measure Spatial.EuclideanSpace3 := volume.restrict (coordinateCube a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_coordinateCube a b hab.le
  let c : ℂ := ((volume : Measure Spatial.EuclideanSpace3).real (coordinateCube a b))⁻¹ •
    (∫ y in coordinateCube a b, g.val (SobolevMultiIndex.zero 1) y)
  have hzero (j : Fin 3) : g.val (sobolevFirstIndex j) =ᵐ[μ] (fun _ => (0 : ℂ)) := by
    have he := LpToLpRestrictCLM_coeFn ℂ (coordinateCube a b) (g.val (sobolevFirstIndex j))
    rw [hd j] at he
    exact he.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have hsum : (fun x => ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2) =ᵐ[μ]
      (fun _ => (0 : ℝ)) := by
    have hh : ∀ᵐ x ∂μ, ∀ j : Fin 3, g.val (sobolevFirstIndex j) x = 0 :=
      (ae_all_iff).mpr hzero
    filter_upwards [hh] with x hx
    simp only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  have hp := sobolev_cube_poincare g a b hab
  have hright : (∫ x in coordinateCube a b,
      ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2) = 0 := by
    exact integral_eq_zero_of_ae hsum
  rw [hright, mul_zero] at hp
  have hm : MemLp (g.val (SobolevMultiIndex.zero 1)) 2 μ :=
    (Lp.memLp _).mono_measure Measure.restrict_le_self
  have hm' : MemLp (fun x => g.val (SobolevMultiIndex.zero 1) x - c) 2 μ :=
    hm.sub (memLp_const c)
  have hi : Integrable (fun x => ‖g.val (SobolevMultiIndex.zero 1) x - c‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
  have hle : (∫ x, ‖g.val (SobolevMultiIndex.zero 1) x - c‖ ^ 2 ∂μ) ≤ 0 := hp
  have heq : (∫ x, ‖g.val (SobolevMultiIndex.zero 1) x - c‖ ^ 2 ∂μ) = 0 :=
    le_antisymm hle (integral_nonneg (fun x => sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp heq
  refine ⟨c, ?_⟩
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

end Spatial.Analysis
