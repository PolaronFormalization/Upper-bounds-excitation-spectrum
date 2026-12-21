import ExcitationUpperBound.Pekar.Electron.ReducedElectronRiesz
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Positivity, self-adjointness and the gap bound of the actual reduced inverse. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma pekarReducedInverseL2_self_pairing (f : Spatial.OnePhonon) :
    ⟪pekarReducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ =
      (pekarElectronForm u (pekarReducedInverseH1 u hmass henergy r hr hpos hu f) : ℂ) := by
  exact (pekarReducedInverseH1_spec u hmass henergy r hr hpos hu f _
    (pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f)).symm.trans
      (pekarElectronSesq_self u hmass henergy _)

lemma pekarReducedInverseL2_hermitian (f g : Spatial.OnePhonon) :
    ⟪pekarReducedInverseL2 u hmass henergy r hr hpos hu f, g⟫_ℂ =
      ⟪f, pekarReducedInverseL2 u hmass henergy r hr hpos hu g⟫_ℂ := by
  let R := pekarReducedInverseH1 u hmass henergy r hr hpos hu
  calc
    _ = pekarElectronSesq u hmass henergy (R f) (R g) :=
      (pekarReducedInverseH1_spec u hmass henergy r hr hpos hu g (R f)
        (pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f)).symm
    _ = star (pekarElectronSesq u hmass henergy (R g) (R f)) :=
      (pekarElectronSesq_conj_symm u hmass henergy (R f) (R g)).symm
    _ = star ⟪(R g).val (SobolevMultiIndex.zero 1), f⟫_ℂ :=
      congrArg star (pekarReducedInverseH1_spec u hmass henergy r hr hpos hu f (R g)
        (pekarReducedInverseH1_mem u hmass henergy r hr hpos hu g))
    _ = _ := inner_conj_symm _ _

lemma pekarReducedInverseL2_positive :
    (pekarReducedInverseL2 u hmass henergy r hr hpos hu).IsPositive := by
  refine ⟨pekarReducedInverseL2_hermitian u hmass henergy r hr hpos hu, ?_⟩
  intro f
  change 0 ≤ (⟪pekarReducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ).re
  rw [pekarReducedInverseL2_self_pairing]
  exact pekarElectronForm_nonneg u hmass henergy _

lemma pekarReducedInverseL2_selfAdjoint :
    IsSelfAdjoint (pekarReducedInverseL2 u hmass henergy r hr hpos hu) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (pekarReducedInverseL2_hermitian u hmass henergy r hr hpos hu)

/-- The inverse norm is bounded by the reciprocal of an actual proved gap. -/
theorem exists_pekarReducedInverse_gap_bound :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ f : Spatial.OnePhonon,
        ‖pekarReducedInverseL2 u hmass henergy r hr hpos hu f‖ ≤ γ⁻¹ * ‖f‖) ∧
      ‖pekarReducedInverseL2 u hmass henergy r hr hpos hu‖ ≤ γ⁻¹ := by
  obtain ⟨γ, hγ, hgap⟩ := exists_pekarElectronForm_l2_gap u hmass henergy r hr hpos hu
  have hbound (f : Spatial.OnePhonon) :
      ‖pekarReducedInverseL2 u hmass henergy r hr hpos hu f‖ ≤ γ⁻¹ * ‖f‖ := by
    let v := pekarReducedInverseH1 u hmass henergy r hr hpos hu f
    have hv := (mem_pekarElectronOrthogonal u v).mp
      (pekarReducedInverseH1_mem u hmass henergy r hr hpos hu f)
    have hg := hgap v hv
    have he := congrArg Complex.re (pekarReducedInverseL2_self_pairing u hmass henergy r hr hpos hu f)
    have hi := (Complex.re_le_norm ⟪pekarReducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ).trans
      (norm_inner_le_norm _ _)
    have hs : γ * ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≤
        ‖v.val (SobolevMultiIndex.zero 1)‖ * ‖f‖ := by
      change (⟪v.val (SobolevMultiIndex.zero 1), f⟫_ℂ).re = pekarElectronForm u v at he
      change (⟪v.val (SobolevMultiIndex.zero 1), f⟫_ℂ).re ≤
        ‖v.val (SobolevMultiIndex.zero 1)‖ * ‖f‖ at hi
      exact hg.trans (he.symm.le.trans hi)
    change ‖v.val (SobolevMultiIndex.zero 1)‖ ≤ γ⁻¹ * ‖f‖
    by_cases hz : ‖v.val (SobolevMultiIndex.zero 1)‖ = 0
    · rw [hz]
      exact mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg _)
    have hp : 0 < ‖v.val (SobolevMultiIndex.zero 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hm : (γ * ‖v.val (SobolevMultiIndex.zero 1)‖) * ‖v.val (SobolevMultiIndex.zero 1)‖ ≤
        ‖f‖ * ‖v.val (SobolevMultiIndex.zero 1)‖ := by nlinarith [hs]
    have hlin := (mul_le_mul_iff_left₀ hp).mp hm
    have hd : ‖v.val (SobolevMultiIndex.zero 1)‖ ≤ ‖f‖ / γ := (le_div_iff₀ hγ).mpr (by nlinarith)
    simpa only [div_eq_mul_inv, mul_comm] using hd
  exact ⟨γ, hγ, hbound, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le) hbound⟩

end Spatial.Analysis
