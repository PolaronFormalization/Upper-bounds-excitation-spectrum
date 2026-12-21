import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelIntegrability

/-! The exact signed radial Newton drop used in the rank-one identity.
Absolute radial moments follow from the existing nonnegative Newton lemma;
no positivity of the linearized candidate is required. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Interval
namespace Spatial.Analysis

theorem signed_radial_newton_first_integrable (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume) :
    IntegrableOn (fun s : ℝ => s * ρ s) (Ioi 0) volume := by
  have h₁a : MemLp (fun x : Spatial.EuclideanSpace3 => |ρ ‖x‖|) 1 volume := by
    simpa only [Real.norm_eq_abs] using h₁.norm
  have h₃a : MemLp (fun x : Spatial.EuclideanSpace3 => |ρ ‖x‖|) 3 volume := by
    simpa only [Real.norm_eq_abs] using h₃.norm
  have hi := newton_radial_first_integrable hρ.abs.measurable (fun s hs => abs_nonneg _)
    h₁a h₃a
  apply hi.mono' (continuous_id.mul hρ).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change |s * ρ s| ≤ s * |ρ s|
  rw [abs_mul, abs_of_pos hs]

private lemma signed_kernel_integrable (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (s ^ 2 / max r s) * ρ s) (Ioi 0) volume := by
  have h₁a : MemLp (fun x : Spatial.EuclideanSpace3 => |ρ ‖x‖|) 1 volume := by
    simpa only [Real.norm_eq_abs] using h₁.norm
  have hi := newton_radial_kernel_integrable hρ.abs.measurable (fun s hs => abs_nonneg _) h₁a hr
  have hm : Measurable (fun s : ℝ => (s ^ 2 / max r s) * ρ s) := by fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (sq_nonneg s) (hr.trans_le (le_max_left r s)).le)]

/-- Newton's potential drop for an actual signed radial L¹∩L³ density. -/
theorem signed_radial_newton_drop (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 ≤ r) :
    coulombPotential (fun x => (ρ ‖x‖ : ℂ)) 0 -
        coulombPotential (fun x => (ρ ‖x‖ : ℂ)) (r • momentumAxis 2) =
      ((4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s : ℝ) : ℂ) := by
  by_cases hrz : r = 0
  · subst r
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  have hfirst := signed_radial_newton_first_integrable ρ hρ h₁ h₃
  have hkernel := signed_kernel_integrable ρ hρ h₁ hrp
  let F : ℝ → ℝ := fun s => s * ρ s - (s ^ 2 / max r s) * ρ s
  have hFi : IntegrableOn F (Ioi 0) volume := hfirst.sub hkernel
  have hsplit : (∫ s in Ioi (0 : ℝ), F s) =
      (∫ s in Ioc (0 : ℝ) r, F s) + ∫ s in Ioi r, F s := by
    have hd : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
      apply disjoint_left.mpr
      intro s hs ht
      exact not_lt_of_ge hs.2 ht
    rw [← Ioc_union_Ioi_eq_Ioi hr]
    exact setIntegral_union hd measurableSet_Ioi
      (hFi.mono_set (fun _ hs => hs.1)) (hFi.mono_set (fun _ hs => hrp.trans hs))
  have htail : (∫ s in Ioi r, F s) = 0 := by
    calc
      _ = ∫ s in Ioi r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        dsimp only [F]
        rw [max_eq_right hs.le]
        field_simp [(hrp.trans hs).ne']
        <;> ring
      _ = 0 := by simp
  have hprefix : (∫ s in Ioc (0 : ℝ) r, F s) =
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s := by
    rw [intervalIntegral.integral_of_le hr]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [F, radialVolterraKernel]
    rw [max_eq_left hs.2]
    ring
  have hdiff : (∫ s in Ioi (0 : ℝ), s * ρ s) -
      (∫ s in Ioi (0 : ℝ), (s ^ 2 / max r s) * ρ s) =
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s := by
    rw [← integral_sub hfirst hkernel]
    change (∫ s in Ioi (0 : ℝ), F s) = _
    rw [hsplit, htail, add_zero, hprefix]
  rw [coulombPotential_radial_zero ρ h₁ h₃, coulombPotential_radial_axis ρ h₁ h₃ hrp,
    ← Complex.ofReal_sub, ← mul_sub, hdiff]

lemma signed_radial_newton_drop_spatial (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) 0 -
        coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      ((4 * Real.pi * ∫ s in (0 : ℝ)..‖x‖,
        radialVolterraKernel ‖x‖ s * ρ s : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · subst x
    simp
  have he : coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (‖x‖ • momentumAxis 2) := by
    rw [coulombPotential_radial_newton ρ h₁ h₃ x hx,
      coulombPotential_radial_axis ρ h₁ h₃ (norm_pos_iff.mpr hx)]
  rw [he]
  exact signed_radial_newton_drop ρ hρ h₁ h₃ (norm_nonneg x)

end Spatial.Analysis
