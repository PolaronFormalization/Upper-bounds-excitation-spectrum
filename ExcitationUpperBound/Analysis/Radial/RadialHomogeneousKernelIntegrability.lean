import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelLocal
import ExcitationUpperBound.Analysis.Potential.NewtonRadialFormula
import ExcitationUpperBound.Analysis.Sobolev.SobolevCrossDensity
import ExcitationUpperBound.Pekar.UnitChoquardProfile

/-! The signed homogeneous Volterra term is genuinely L². The first radial
moment of |Qv| follows from the already verified Newton integrability
lemma and the actual H¹ cross-density bounds. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Interval
namespace Spatial.Analysis

private lemma radialHomogeneousVolterraTerm_bound_by_moment
    (q v : ℝ → ℝ) (hq : Continuous q) (hv : Continuous v)
    (hi : IntegrableOn (fun s : ℝ => s * |q s * v s|) (Ioi 0) volume)
    {r : ℝ} (hr : 0 ≤ r) :
    |radialHomogeneousVolterraTerm q v r| ≤
      (8 * Real.pi * ∫ s in Ioi (0 : ℝ), s * |q s * v s|) * |q r| := by
  by_cases hz : r = 0
  · subst r
    rw [radialHomogeneousVolterraTerm_zero, abs_zero]
    have hM : 0 ≤ ∫ s in Ioi (0 : ℝ), s * |q s * v s| := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg hs.le (abs_nonneg _)
    positivity
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hfi : IntegrableOn (fun s => radialVolterraKernel r s * q s * v s) (Ioc 0 r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (((hk.mul hq).mul hv).intervalIntegrable 0 r)
  have hgi := hi.mono_set (show Ioc (0 : ℝ) r ⊆ Ioi 0 from fun s hs => hs.1)
  have hmono : (∫ s in Ioc (0 : ℝ) r, |radialVolterraKernel r s * q s * v s|) ≤
      ∫ s in Ioc (0 : ℝ) r, s * |q s * v s| := by
    apply integral_mono_ae hfi.norm hgi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hkn := radialVolterraKernel_nonneg hrp ⟨hs.1.le, hs.2⟩
    have hkb : radialVolterraKernel r s ≤ s := by
      unfold radialVolterraKernel
      calc
        s * (1 - s / r) ≤ s * 1 := mul_le_mul_of_nonneg_left
          (sub_le_self 1 (div_nonneg hs.1.le hr)) hs.1.le
        _ = s := mul_one _
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right hkb (abs_nonneg _)
  have htail : (∫ s in Ioc (0 : ℝ) r, s * |q s * v s|) ≤
      ∫ s in Ioi (0 : ℝ), s * |q s * v s| := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg hs.le (abs_nonneg _)
    · exact Eventually.of_forall (fun s hs => hs.1)
  have hb : |∫ s in (0 : ℝ)..r, radialVolterraKernel r s * q s * v s| ≤
      ∫ s in Ioi (0 : ℝ), s * |q s * v s| := by
    rw [intervalIntegral.integral_of_le hr, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hmono.trans htail)
  unfold radialHomogeneousVolterraTerm
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  calc
    _ ≤ (8 * Real.pi * |q r|) *
        (∫ s in Ioi (0 : ℝ), s * |q s * v s|) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Actual radial H¹ representatives give W(q,v)∈L², including for signed
v. All cross-density integrability follows from the original graph. -/
theorem radialHomogeneousVolterraTerm_memLp_two
    (q v : ℝ → ℝ) (hq : Continuous q) (hv : Continuous v)
    (g h : SobolevWeakSpace 1)
    (hg : g.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (q ‖x‖ : ℂ)))
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (v ‖x‖ : ℂ))) :
    MemLp (fun x : Spatial.EuclideanSpace3 =>
      (radialHomogeneousVolterraTerm q v ‖x‖ : ℂ)) 2 volume := by
  let ρ : ℝ → ℝ := fun s => |q s * v s|
  have hρae : (fun x : Spatial.EuclideanSpace3 => ‖sobolevCrossDensity g h x‖) =ᵐ[volume]
      (fun x => ρ ‖x‖) := by
    filter_upwards [hg, hh] with x hx hy
    change |(star (g.val (SobolevMultiIndex.zero 1) x) *
      h.val (SobolevMultiIndex.zero 1) x).re| = _
    rw [hx, hy]
    have hs : star (q ‖x‖ : ℂ) = (q ‖x‖ : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
    rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h₁ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 1 volume :=
    (memLp_congr_ae hρae).mp (sobolevCrossDensity_memLp_one g h).norm
  have h₃ : MemLp (fun x : Spatial.EuclideanSpace3 => ρ ‖x‖) 3 volume :=
    (memLp_congr_ae hρae).mp (sobolevCrossDensity_memLp_three g h).norm
  have hi := newton_radial_first_integrable (hq.mul hv).abs.measurable
    (fun s hs => abs_nonneg (q s * v s)) h₁ h₃
  let M : ℝ := ∫ s in Ioi (0 : ℝ), s * |q s * v s|
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg hs.le (abs_nonneg _)
  have hqae : (fun x : Spatial.EuclideanSpace3 => ‖g.val (SobolevMultiIndex.zero 1) x‖) =ᵐ[volume]
      (fun x => |q ‖x‖|) := by
    filter_upwards [hg] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs]
  have hq₂ : MemLp (fun x : Spatial.EuclideanSpace3 => |q ‖x‖|) 2 volume :=
    (memLp_congr_ae hqae).mp (Lp.memLp (g.val (SobolevMultiIndex.zero 1))).norm
  have hb : MemLp (fun x : Spatial.EuclideanSpace3 => (8 * Real.pi * M) * |q ‖x‖|) 2 volume :=
    hq₂.const_mul _
  have hcont : Continuous (fun x : Spatial.EuclideanSpace3 =>
      (radialHomogeneousVolterraTerm q v ‖x‖ : ℂ)) := by
    have hc : Continuous (fun x : Spatial.EuclideanSpace3 => radialHomogeneousVolterraTerm q v ‖x‖) :=
      (radialHomogeneousVolterraTerm_continuousOn q v hq hv).comp_continuous continuous_norm
        (fun x => norm_nonneg x)
    exact Complex.ofRealCLM.continuous.comp hc
  apply hb.mono' hcont.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact radialHomogeneousVolterraTerm_bound_by_moment q v hq hv hi (norm_nonneg x))

/-- The literal radial scalar profile of the actual unit-Choquard vector. -/
def pekarUnitChoquardRadialProfile (r : ℝ) : ℝ :=
  (pekarUnitChoquardRepresentative (r • momentumAxis 2)).re

lemma pekarUnitChoquardRadialProfile_continuous : Continuous pekarUnitChoquardRadialProfile := by
  have hc : Continuous (fun r : ℝ => r • momentumAxis 2) := by fun_prop
  exact Complex.continuous_re.comp (pekarUnitChoquardRepresentative_contDiff.continuous.comp hc)

lemma pekarUnitChoquardRepresentative_radial_profile (x : Spatial.EuclideanSpace3) :
    pekarUnitChoquardRepresentative x = (pekarUnitChoquardRadialProfile ‖x‖ : ℂ) := by
  have he := pekarUnitChoquardRepresentative_radial x (‖x‖ • momentumAxis 2)
    (by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
      momentumAxis_norm, mul_one])
  apply Complex.ext
  · change (pekarUnitChoquardRepresentative x).re =
      (pekarUnitChoquardRepresentative (‖x‖ • momentumAxis 2)).re
    exact congrArg Complex.re he
  · simp only [pekarUnitChoquardRepresentative_im, Complex.ofReal_im]

/-- The signed W term for the actual Q and any continuous real radial H¹
representative is L². This is proved before using any sign of the candidate. -/
theorem pekarUnitChoquard_volterraTerm_memLp_two
    (v : ℝ → ℝ) (hv : Continuous v) (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (v ‖x‖ : ℂ))) :
    MemLp (fun x : Spatial.EuclideanSpace3 =>
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)) 2 volume := by
  apply radialHomogeneousVolterraTerm_memLp_two pekarUnitChoquardRadialProfile v
    pekarUnitChoquardRadialProfile_continuous hv pekarUnitChoquard h
    (pekarUnitChoquard_zeroth_ae.trans
      (Eventually.of_forall pekarUnitChoquardRepresentative_radial_profile)) hh

end Spatial.Analysis
