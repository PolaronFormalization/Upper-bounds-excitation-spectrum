import ExcitationUpperBound.Pekar.Electron.ReducedInverseUniqueness
import ExcitationUpperBound.Pekar.Electron.ReducedInverseSquareRoot
import ExcitationUpperBound.Pekar.EulerEquation

/-! The original reduced inverse tested against arbitrary H¹ vectors.
The ground-state projection is retained explicitly; no H² regularity or
unbounded electron operator realization is required. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
variable (u : SobolevWeakSpace 1)
  (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
  (henergy : pekarElectronEnergy u=pekarMassEnergy 1)

def pekarElectronGroundProjection : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (innerSL ℂ (u.val (SobolevMultiIndex.zero 1))).smulRight
    (u.val (SobolevMultiIndex.zero 1))

def pekarElectronExcitationProjection : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  ContinuousLinearMap.id ℂ _ - pekarElectronGroundProjection u

theorem pekarElectronExcitationProjection_apply (f : Spatial.OnePhonon) :
    pekarElectronExcitationProjection u f = f-
      ⟪u.val (SobolevMultiIndex.zero 1),f⟫_ℂ • u.val (SobolevMultiIndex.zero 1) := rfl

theorem pekarElectronSesq_ground_left (h : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy u h=0 := by
  have hE := pekar_minimizer_weak_euler u hmass henergy h
  unfold pekarElectronSesq
  rw [pekarPotentialCLM_apply]
  change _ - _ - ⟪pekarPotentialElectron u,h.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0
  linear_combination hE

theorem pekarElectronSesq_ground_right (h : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy h u=0 := by
  rw [← pekarElectronSesq_conj_symm,pekarElectronSesq_ground_left]
  exact star_zero _

include hmass in
theorem pekarElectronGroundProjection_norm_le : ‖pekarElectronGroundProjection u‖ ≤ 1 := by
  have hnorm : ‖u.val (SobolevMultiIndex.zero 1)‖=1 := by
    nlinarith [hmass,norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖⟪u.val (SobolevMultiIndex.zero 1),f⟫_ℂ • u.val (SobolevMultiIndex.zero 1)‖ ≤ 1*‖f‖
  rw [norm_smul,hnorm,mul_one]
  simpa only [hnorm] using norm_inner_le_norm (u.val (SobolevMultiIndex.zero 1)) f

include hmass in
theorem pekarElectronExcitationProjection_norm_le : ‖pekarElectronExcitationProjection u‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  have hI : ‖ContinuousLinearMap.id ℂ Spatial.OnePhonon‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith [pekarElectronGroundProjection_norm_le u hmass]

variable (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
  (hpositive : ∀ x, 0 < ρ x)
  (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x => (ρ x : ℂ))
local notation "R" => pekarReducedInverseH1 u hmass henergy ρ hρ hpositive hu
local notation "S" => pekarReducedInverseSquareRoot u hmass henergy ρ hρ hpositive hu

/-- Full weak equation h_Pek Rf=Qf, on every original H¹ test vector. -/
theorem pekarReducedInverseH1_weak_form (f : Spatial.OnePhonon) (x : SobolevWeakSpace 1) :
    pekarElectronSesq u hmass henergy x (R f) =
      ⟪x.val (SobolevMultiIndex.zero 1),pekarElectronExcitationProjection u f⟫_ℂ := by
  let c : ℂ := ⟪u.val (SobolevMultiIndex.zero 1),x.val (SobolevMultiIndex.zero 1)⟫_ℂ
  have hx : x-c • u ∈ pekarElectronOrthogonal u := by
    change ⟪u.val (SobolevMultiIndex.zero 1),
      x.val (SobolevMultiIndex.zero 1)-c • u.val (SobolevMultiIndex.zero 1)⟫_ℂ=0
    have hnorm : ‖u.val (SobolevMultiIndex.zero 1)‖=1 := by
      nlinarith [hmass,norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hnorm]
    simp [c]
  have h := pekarReducedInverseH1_spec u hmass henergy ρ hρ hpositive hu f (x-c • u) hx
  rw [pekarElectronSesq_sub_left,pekarElectronSesq_smul_left,
    pekarElectronSesq_ground_left,mul_zero,sub_zero] at h
  change pekarElectronSesq u hmass henergy x (R f) =
    ⟪x.val (SobolevMultiIndex.zero 1)-c • u.val (SobolevMultiIndex.zero 1),f⟫_ℂ at h
  rw [h,pekarElectronExcitationProjection_apply,inner_sub_left,inner_smul_left,
    inner_sub_right,inner_smul_right]
  have hc : (starRingEnd ℂ) c = ⟪x.val (SobolevMultiIndex.zero 1),u.val (SobolevMultiIndex.zero 1)⟫_ℂ :=
    inner_conj_symm _ _
  rw [hc]
  ring

theorem pekarReducedInverseH1_energy (f : Spatial.OnePhonon) :
    pekarElectronForm u (R f) = ‖S f‖^2 := by
  have hself := pekarReducedInverseL2_self_pairing u hmass henergy ρ hρ hpositive hu f
  have hs := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right S f
  have hS : (S).adjoint = S :=
    (pekarReducedInverseSquareRoot_isPositive u hmass henergy ρ hρ hpositive hu).isSymmetric.clm_adjoint_eq
  rw [hS,pekarReducedInverseSquareRoot_comp_self,inner_re_symm] at hs
  rw [hself] at hs
  exact hs.symm

end Spatial.Analysis
