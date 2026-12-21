import ExcitationUpperBound.Analysis.Potential.NewtonPotentialIntegral
import ExcitationUpperBound.Analysis.Potential.NewtonRadialDerivative

/-! The finite one-dimensional Newton formula and its exact derivative.
All radial integrability is derived from actual spatial L¹/L³ hypotheses
using the already verified polar Tonelli formula. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology ENNReal
namespace Spatial.Analysis

private lemma radial_weight_integrable_of_spatial {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (hi : Integrable (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) volume) :
    IntegrableOn (fun s : ℝ => s ^ 2 * ρ s) (Ioi 0) volume := by
  have hfinite : (∫⁻ x : Spatial.EuclideanSpace3, ENNReal.ofReal (ρ ‖x‖)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => hn ‖x‖ (norm_nonneg x)))).mp hi.2
  rw [lintegral_radial_spatial (fun s => ENNReal.ofReal (ρ s)) hρ.ennreal_ofReal] at hfinite
  have hc : ENNReal.ofReal (4 * Real.pi) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4 * Real.pi))
  have hr := ENNReal.lt_top_of_mul_ne_top_right (ne_of_lt hfinite) hc
  have hm : Measurable (fun s : ℝ => s ^ 2 * ρ s) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s => s ^ 2 * ρ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (sq_nonneg _) (hn s (le_of_lt hs))
  apply (hasFiniteIntegral_iff_ofReal hnonneg).mpr
  simpa only [ENNReal.ofReal_mul (sq_nonneg _)] using hr

theorem newton_radial_square_integrable {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume) :
    IntegrableOn (fun s : ℝ => s ^ 2 * ρ s) (Ioi 0) volume :=
  radial_weight_integrable_of_spatial hρ hn (memLp_one_iff_integrable.mp h₁)

theorem newton_radial_first_integrable {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume) :
    IntegrableOn (fun s : ℝ => s * ρ s) (Ioi 0) volume := by
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => ‖x‖⁻¹ * ρ ‖x‖) volume := by
    simpa only [zero_sub, norm_neg] using
      integrable_real_coulombIntegrand h₁ h₃ (0 : Spatial.EuclideanSpace3)
  have hw := radial_weight_integrable_of_spatial
    (show Measurable (fun s : ℝ => s⁻¹ * ρ s) by fun_prop)
    (fun s hs => mul_nonneg (inv_nonneg.mpr hs) (hn s hs)) hi
  apply hw.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  change s ^ 2 * (s⁻¹ * ρ s) = s * ρ s
  field_simp [hs0.ne']
  <;> ring

theorem newton_radial_kernel_integrable {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (s ^ 2 / max r s) * ρ s) (Ioi 0) volume := by
  have hi := (newton_radial_square_integrable hρ hn h₁).const_mul (1 / r)
  have hm : Measurable (fun s : ℝ => (s ^ 2 / max r s) * ρ s) := by fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  have hmax : 0 < max r s := hr.trans_le (le_max_left _ _)
  have hρs := hn s hs0.le
  change ‖(s ^ 2 / max r s) * ρ s‖ ≤ (1 / r) * (s ^ 2 * ρ s)
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hmax.le) hρs)]
  have hb := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hr (le_max_left r s)) (mul_nonneg (sq_nonneg s) hρs)
  convert hb using 1 <;> ring

private lemma radial_integral_split {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Ioi 0) volume) :
    (∫ s in Ioi (0 : ℝ), g s) = (∫ s in Ioc (0 : ℝ) r, g s) + ∫ s in Ioi r, g s := by
  have hd : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    apply disjoint_left.mpr
    intro s hs ht
    exact not_lt_of_ge hs.2 ht
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  exact setIntegral_union hd measurableSet_Ioi
    (hg.mono_set (fun _ hs => hs.1)) (hg.mono_set (fun _ hs => hr.trans hs))

theorem newton_radial_kernel_split {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioi (0 : ℝ), (s ^ 2 / max r s) * ρ s) =
      (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r + ∫ s in Ioi r, s * ρ s := by
  rw [radial_integral_split hr (newton_radial_kernel_integrable hρ hn h₁ hr)]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · calc
      _ = ∫ s in Ioc (0 : ℝ) r, (1 / r) * (s ^ 2 * ρ s) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        change (s ^ 2 / max r s) * ρ s = (1 / r) * (s ^ 2 * ρ s)
        rw [max_eq_left hs.2]
        ring
      _ = _ := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hr.le]
        ring
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hsr : r < s := hs
    have hs0 : 0 < s := hr.trans hsr
    change (s ^ 2 / max r s) * ρ s = s * ρ s
    rw [max_eq_right hsr.le]
    field_simp [hs0.ne']
    <;> ring

theorem newton_radial_first_tail {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioi r, s * ρ s) = (∫ s in Ioi (0 : ℝ), s * ρ s) -
      ∫ s in (0 : ℝ)..r, s * ρ s := by
  have he := radial_integral_split hr (newton_radial_first_integrable hρ hn h₁ h₃)
  rw [← intervalIntegral.integral_of_le hr.le] at he
  linarith

theorem coulombPotential_radial_formula {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    (coulombPotential (fun x => (ρ ‖x‖ : ℂ)) (r • momentumAxis 2)).re =
      4 * Real.pi * ((∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r + ∫ s in Ioi r, s * ρ s) := by
  rw [coulombPotential_radial_axis ρ h₁ h₃ hr, Complex.ofReal_re,
    newton_radial_kernel_split hρ hn h₁ hr]

theorem coulombPotential_radial_hasDerivAt {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => (coulombPotential (fun x => (ρ ‖x‖ : ℂ))
      (t • momentumAxis 2)).re)
      (-(4 * Real.pi) * (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r ^ 2) r := by
  let C := ∫ s in Ioi (0 : ℝ), s * ρ s
  have hd := (newton_radial_combination_hasDerivAt ρ hρ C r hr.ne').const_mul (4 * Real.pi)
  have he : (fun t : ℝ => (coulombPotential (fun x => (ρ ‖x‖ : ℂ))
      (t • momentumAxis 2)).re) =ᶠ[𝓝 r]
      fun t => (4 * Real.pi) * ((∫ s in (0 : ℝ)..t, s ^ 2 * ρ s) / t + C -
        ∫ s in (0 : ℝ)..t, s * ρ s) := by
    filter_upwards [lt_mem_nhds hr] with t ht
    rw [coulombPotential_radial_formula hρ.measurable hn h₁ h₃ ht,
      newton_radial_first_tail hρ.measurable hn h₁ h₃ ht]
    dsimp only [C]
    ring
  convert hd.congr_of_eventuallyEq he using 1 <;> ring

theorem coulombPotential_radial_deriv_neg {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (hp : ∀ s : ℝ, 0 < s → 0 < ρ s)
    (h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ => (coulombPotential (fun x => (ρ ‖x‖ : ℂ))
      (t • momentumAxis 2)).re) r < 0 := by
  rw [(coulombPotential_radial_hasDerivAt hρ hn h₁ h₃ hr).deriv]
  have hJ : 0 < ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_id.pow 2).mul hρ).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (sq_pos_of_pos hs.1) (hp s hs.1)
    · exact hr
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hJ) (sq_pos_of_pos hr)

end Spatial.Analysis
