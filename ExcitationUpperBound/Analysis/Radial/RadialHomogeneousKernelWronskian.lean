import ExcitationUpperBound.Pekar.UnitChoquardRadialEquation
import ExcitationUpperBound.Analysis.Radial.RadialVolterraWronskian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Positive-initial-data propagation for the literal homogeneous equation.
The ground profile's flux is derived from its PDE; the candidate flux is an
explicit classical equation, not an assumed weak-to-classical implication. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Interval
namespace Spatial.Analysis

private lemma homogeneous_W_pos (v : ℝ → ℝ) (hv : Continuous v)
    {r : ℝ} (hr : 0 < r) (hpre : ∀ s ∈ Ioo 0 r, 0 < v s) :
    0 < radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hi : 0 < ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s * pekarUnitChoquardRadialProfile s * v s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hk.mul pekarUnitChoquardRadialProfile_continuous).mul hv).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (mul_pos (radialVolterraKernel_pos hr hs)
        (pekarUnitChoquardRadialProfile_pos s)) (hpre s hs)
    · exact hr
  exact mul_pos (mul_pos (by positivity) (pekarUnitChoquardRadialProfile_pos r)) hi

lemma radialHomogeneousWronskian_hasDerivAt (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialVolterraWronskian v pekarUnitChoquardRadialProfile)
      (r ^ 2 * pekarUnitChoquardRadialProfile r *
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r) r := by
  have hvd := ((hv.differentiable (by simp)) r).hasDerivAt
  have hqd := ((pekarUnitChoquardRadialProfile_contDiff.differentiable (by simp)) r).hasDerivAt
  have hd := ((hflux r hr).mul hqd).sub ((pekarUnitChoquardRadialProfile_flux hr).mul hvd)
  convert hd using 1
  · funext t
    unfold radialVolterraWronskian
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · ring

lemma radialHomogeneousWronskian_eq_integral (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraWronskian v pekarUnitChoquardRadialProfile r =
      ∫ s in (0 : ℝ)..r, s ^ 2 * pekarUnitChoquardRadialProfile s *
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s := by
  have hH : Continuous (radialVolterraWronskian v pekarUnitChoquardRadialProfile) :=
    (continuous_id.pow 2).mul
      ((pekarUnitChoquardRadialProfile_continuous.mul (hv.continuous_deriv (by simp))).sub
        ((pekarUnitChoquardRadialProfile_contDiff.continuous_deriv (by simp)).mul hv.continuous))
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * pekarUnitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s) (Ici 0) :=
    ((continuous_id.pow 2).mul pekarUnitChoquardRadialProfile_continuous).continuousOn.mul
      (radialHomogeneousVolterraTerm_continuousOn _ _ pekarUnitChoquardRadialProfile_continuous hv.continuous)
  have hI : IntervalIntegrable (fun s : ℝ => s ^ 2 * pekarUnitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (hF.mono (fun s hs => hs.1))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hH.continuousOn
    (fun s hs => radialHomogeneousWronskian_hasDerivAt v hv hflux hs.1) hI
  simpa only [radialVolterraWronskian, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]
    using he.symm

private lemma homogeneous_ratio_deriv_pos (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 < r) (hpre : ∀ s ∈ Ioo 0 r, 0 < v s) :
    0 < deriv (fun s : ℝ => v s / pekarUnitChoquardRadialProfile s) r := by
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * pekarUnitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s) (Ici 0) :=
    ((continuous_id.pow 2).mul pekarUnitChoquardRadialProfile_continuous).continuousOn.mul
      (radialHomogeneousVolterraTerm_continuousOn _ _ pekarUnitChoquardRadialProfile_continuous hv.continuous)
  have hi : 0 < ∫ s in (0 : ℝ)..r, s ^ 2 * pekarUnitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (ContinuousOn.intervalIntegrable_of_Icc hr.le (hF.mono (fun s hs => hs.1)))
    · intro s hs
      exact mul_pos (mul_pos (sq_pos_of_pos hs.1) (pekarUnitChoquardRadialProfile_pos s))
        (homogeneous_W_pos v hv.continuous hs.1 (fun z hz => hpre z ⟨hz.1, hz.2.trans hs.2⟩))
    · exact hr
  rw [← radialHomogeneousWronskian_eq_integral v hv hflux hr.le] at hi
  have hn : 0 < deriv v r * pekarUnitChoquardRadialProfile r -
      v r * deriv pekarUnitChoquardRadialProfile r := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp
    convert hi using 1
    unfold radialVolterraWronskian
    ring
  have hd := (((hv.differentiable (by simp)) r).hasDerivAt).div
    (((pekarUnitChoquardRadialProfile_contDiff.differentiable (by simp)) r).hasDerivAt)
    (pekarUnitChoquardRadialProfile_pos r).ne'
  change HasDerivAt (fun s : ℝ => v s / pekarUnitChoquardRadialProfile s) _ r at hd
  rw [hd.deriv]
  exact div_pos hn (sq_pos_of_pos (pekarUnitChoquardRadialProfile_pos r))

/-- Positive initial data propagate to every radius for the actual
homogeneous flux equation. No square-integrability conclusion is presumed. -/
theorem radialHomogeneous_positive_of_initial (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    (hzero : 0 < v 0) : ∀ r : ℝ, 0 ≤ r → 0 < v r := by
  intro R hR
  by_contra hbad
  have hbadR : v R ≤ 0 := le_of_not_gt hbad
  let S : Set ℝ := Icc 0 R ∩ {r | v r ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hv.continuous continuous_const)
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn ⟨R, ⟨⟨hR, le_rfl⟩, hbadR⟩⟩ continuous_id.continuousOn
  have htp : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ht.1.1
    have hh := ht.2
    rw [he] at hh
    exact (not_le_of_gt hzero) hh
  have hpre : ∀ s ∈ Ico 0 t, 0 < v s := by
    intro s hs
    by_contra hh
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, le_of_not_gt hh⟩
    exact (not_le_of_gt hs.2) (hmin hsS)
  have hratio : StrictMonoOn (fun r => v r / pekarUnitChoquardRadialProfile r) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (hv.continuous.continuousOn.div pekarUnitChoquardRadialProfile_continuous.continuousOn
        (fun s hs => (pekarUnitChoquardRadialProfile_pos s).ne'))
    intro s hs
    have hs' : s ∈ Ioo 0 t := by simpa only [interior_Icc] using hs
    exact homogeneous_ratio_deriv_pos v hv hflux hs'.1
      (fun z hz => hpre z ⟨hz.1.le, hz.2.trans hs'.2⟩)
  have hh := hratio (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, htp.le⟩)
    (show t ∈ Icc 0 t from ⟨htp.le, le_rfl⟩) htp
  have hrat0 : 0 < v 0 / pekarUnitChoquardRadialProfile 0 :=
    div_pos hzero (pekarUnitChoquardRadialProfile_pos 0)
  have htpos : 0 < v t := by
    have hp := mul_pos (hrat0.trans hh) (pekarUnitChoquardRadialProfile_pos t)
    rw [div_mul_cancel₀ _ (pekarUnitChoquardRadialProfile_pos t).ne'] at hp
    exact hp
  exact (not_le_of_gt htpos) ht.2

end Spatial.Analysis
