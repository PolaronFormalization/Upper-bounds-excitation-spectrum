import ExcitationUpperBound.Pekar.Hessian.ResponseOperator
import ExcitationUpperBound.Pekar.Hessian.HessianForcingDensityPairing
import ExcitationUpperBound.Pekar.Electron.ReducedElectronSquareCompletion

/-! The electronic square for the field Hessian 1 − K, and the bound K ≤ 1
from genuine joint quadratic nonnegativity. No spectral assumption enters. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)
private local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

private lemma chosen_square_real_inner_eq_re (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

private lemma chosen_forcing_eq_raw :
    hessianElectronForcing pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three =
      hessianElectronForcing (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
        (sobolev_memLp_three pekarCenteredMinimizer) := by
  have hc : pekarCenteredRepresentative_memLp_three.toLp pekarCenteredRepresentative =
      (sobolev_memLp_three pekarCenteredMinimizer).toLp
        (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) := by
    apply Lp.ext
    exact pekarCenteredRepresentative_memLp_three.coeFn_toLp.trans
      (pekarCenteredRepresentative_ae.symm.trans (sobolev_memLp_three pekarCenteredMinimizer).coeFn_toLp.symm)
  unfold hessianElectronForcing hessianRieszProduct
  rw [hc]

/-- The exact chosen forcing, on the literal source real field. -/
def responseOperatorForcing : F →L[ℝ] Spatial.OnePhonon :=
  ((hessianElectronForcing pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three).restrictScalars ℝ).comp hessianRealFieldInclusion

lemma responseOperatorForcing_pairing (h : SobolevWeakSpace 1) (η : F) :
    ⟪responseOperatorForcing η, h.val (SobolevMultiIndex.zero 1)⟫_ℝ =
      -2 * ⟪hessianRealFieldInclusion η, sobolevCrossDensityField pekarCenteredMinimizer h⟫_ℝ := by
  change ⟪hessianElectronForcing pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
    (hessianRealFieldInclusion η), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = _
  rw [chosen_forcing_eq_raw]
  exact hessianElectronForcing_crossDensity_pairing pekarCenteredMinimizer h
    (SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer (SobolevMultiIndex.zero 1)) η

lemma electronResponse_mem (η : F) :
    electronResponse η ∈ pekarElectronOrthogonal pekarCenteredMinimizer :=
  hessianElectronResponse_mem pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae pekarCenteredRepresentative
    pekarCenteredRepresentative_memLp_three (hessianRealFieldInclusion η)

private lemma chosen_orthogonal_real (h : SobolevWeakSpace 1)
    (hh : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer) :
    ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1), h.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0 := by
  have hc := (mem_pekarElectronOrthogonal pekarCenteredMinimizer h).mp hh
  rw [real_inner_comm, chosen_square_real_inner_eq_re, hc, Complex.zero_re]

/-- The literal joint quadratic is the actual electron square plus I−K. -/
theorem hessian_electron_square (h : SobolevWeakSpace 1)
    (hh : h ∈ pekarElectronOrthogonal pekarCenteredMinimizer) (η : F) :
    pekarElectronVariationQuadratic pekarCenteredMinimizer h -
        3 * pekarMassEnergy 1 * ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        ‖hessianRealFieldInclusion η -
          (2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer h‖ ^ 2 =
      pekarElectronForm pekarCenteredMinimizer (h + electronResponse η) +
        ‖η‖ ^ 2 - ⟪η, responseOperator η⟫_ℝ := by
  let f := responseOperatorForcing η
  have ht : pekarReducedInverseH1 pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae f = electronResponse η := rfl
  have he := pekarElectron_square_completion pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae h hh (-f) 1 (by norm_num)
  simp only [one_mul, inv_one, one_smul, map_neg, inner_neg_left, inner_neg_right,
    Complex.neg_re, neg_neg, sub_neg_eq_add] at he
  rw [ht] at he
  have hp : (⟪f, pekarReducedInverseL2 pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae f⟫_ℂ).re =
      pekarElectronForm pekarCenteredMinimizer (electronResponse η) := by
    calc
      _ = (⟪pekarReducedInverseL2 pekarCenteredMinimizer pekarCenteredMinimizer_mass
          pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
          pekarHessianRealProfile_pos pekarHessianRealProfile_ae f, f⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) _ _
      _ = _ := by
        have hs := congrArg Complex.re (pekarReducedInverseL2_self_pairing pekarCenteredMinimizer
          pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
          pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae f)
        simpa only [Complex.ofReal_re, ht] using hs
  have hf : (⟪f, h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      -2 * ⟪hessianRealFieldInclusion η, sobolevCrossDensityField pekarCenteredMinimizer h⟫_ℝ := by
    rw [← chosen_square_real_inner_eq_re]
    exact responseOperatorForcing_pairing h η
  rw [hp, hf] at he
  have hj := pekar_joint_quadratic_square_identity pekarCenteredMinimizer h (hessianRealFieldInclusion η)
  change _ = pekarElectronForm pekarCenteredMinimizer h + ‖hessianRealFieldInclusion η‖ ^ 2 -
    4 * ⟪hessianRealFieldInclusion η, sobolevCrossDensityField pekarCenteredMinimizer h⟫_ℝ at hj
  rw [hj, norm_hessianRealFieldInclusion, responseOperator_diagonal]
  linarith

/-- K≤I follows from the proved joint second variation at h=−Tη. -/
theorem responseOperator_quadratic_le_norm (η : F) :
    ⟪η, responseOperator η⟫_ℝ ≤ ‖η‖ ^ 2 := by
  have hm : -electronResponse η ∈ pekarElectronOrthogonal pekarCenteredMinimizer :=
    (pekarElectronOrthogonal pekarCenteredMinimizer).neg_mem (electronResponse_mem η)
  have hn := pekar_minimizer_joint_quadratic_nonneg pekarCenteredMinimizer
    (-electronResponse η) pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    (chosen_orthogonal_real _ hm) (hessianRealFieldInclusion η)
  have hs := hessian_electron_square (-electronResponse η) hm η
  simp only [neg_add_cancel, pekarElectronForm_zero, zero_add] at hs
  rw [hs] at hn
  linarith

/-- Positivity of the field Hessian H = 1 − K. -/
lemma hessian_positive : hessian.IsPositive := by
  unfold hessian
  have hk := responseOperator_traceEstimate.2.1.isSymmetric
  refine ⟨?_, ?_⟩
  · intro η ζ
    change ⟪η - responseOperator η, ζ⟫_ℝ = ⟪η, ζ - responseOperator ζ⟫_ℝ
    have hsym := hk η ζ
    change ⟪responseOperator η, ζ⟫_ℝ = ⟪η, responseOperator ζ⟫_ℝ at hsym
    rw [inner_sub_left, inner_sub_right, hsym]
  · intro η
    change 0 ≤ ⟪η - responseOperator η, η⟫_ℝ
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hcomm : ⟪responseOperator η, η⟫_ℝ = ⟪η, responseOperator η⟫_ℝ := real_inner_comm _ _
    rw [hcomm]
    exact sub_nonneg.mpr (responseOperator_quadratic_le_norm η)

end Spatial.Analysis
