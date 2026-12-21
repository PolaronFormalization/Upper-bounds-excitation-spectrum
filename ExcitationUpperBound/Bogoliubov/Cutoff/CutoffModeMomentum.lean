import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseSobolev

/-! Positive-response cutoff eigenmodes belong to the genuine one-phonon
H¹ space. Their response-weighted squared gradients have the sharp linear
ultraviolet bound needed for the squeezed-state momentum estimate. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Analysis
set_option maxHeartbeats 1000000

/-- Kernel directions are retained in the full eigenbasis; the modes which
are actually squeezed are precisely those with positive response weight. -/
abbrev PekarPositiveCutoffModeIndex (L : ℝ) :=
  {i : PekarCutoffFieldModeIndex L // 0 < pekarCutoffResponseWeight L i}

theorem pekarCutoffResponseColumns_inner (L : ℝ) (i j : PekarCutoffFieldModeIndex L) :
    ⟪pekarCutoffResponseFactor L (pekarCutoffComplexBasis L i),
      pekarCutoffResponseFactor L (pekarCutoffComplexBasis L j)⟫_ℂ =
      if i=j then (pekarCutoffResponseWeight L j : ℂ) else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪pekarCutoffComplexBasis L i,
    pekarCutoffResponseOperator L (pekarCutoffComplexBasis L j)⟫_ℂ = _
  rw [pekarCutoffComplexBasis_eigenvector, inner_smul_right,
    orthonormal_iff_ite.mp (pekarCutoffComplexBasis L).orthonormal]
  split_ifs <;> simp

private theorem inverse_sqrt_square_weight {d : ℝ} (hd : 0 < d) :
    (Real.sqrt d)⁻¹ * ((Real.sqrt d)⁻¹ * d) = 1 := by
  have hs := Real.sq_sqrt hd.le
  have hn := (Real.sqrt_pos.mpr hd).ne'
  field_simp
  nlinarith

/-- The normalized actual response image A_L u_i / sqrt(d_i). -/
def pekarCutoffResponseSingularVector (L : ℝ) (i : PekarPositiveCutoffModeIndex L) :
    Spatial.OnePhonon :=
  ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) •
    pekarCutoffResponseFactor L (pekarCutoffComplexBasis L i.val)

theorem pekarCutoffResponseSingularVector_orthonormal (L : ℝ) :
    Orthonormal ℂ (pekarCutoffResponseSingularVector L) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [pekarCutoffResponseSingularVector, pekarCutoffResponseSingularVector,
    inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    pekarCutoffResponseColumns_inner]
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    exact_mod_cast inverse_sqrt_square_weight i.property
  · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rw [if_neg hv, if_neg hij]
    ring

/-- The original positive eigenmode, as an actual H¹ graph element.
Its value is proved equal to the existing complex cutoff basis vector. -/
def pekarCutoffModeSobolev (L : ℝ) (i : PekarPositiveCutoffModeIndex L) : SobolevWeakSpace 1 :=
  ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) •
    pekarCutoffAdjointResponseSobolev L (pekarCutoffResponseSingularVector L i)

theorem pekarCutoffModeSobolev_zeroth (L : ℝ) (i : PekarPositiveCutoffModeIndex L) :
    (pekarCutoffModeSobolev L i).val (SobolevMultiIndex.zero 1) =
      pekarCutoffComplexBasis L i.val := by
  change ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) •
    (pekarCutoffAdjointResponseSobolev L (pekarCutoffResponseSingularVector L i)).val
      (SobolevMultiIndex.zero 1) = _
  rw [pekarCutoffAdjointResponseSobolev_zeroth, pekarCutoffResponseSingularVector, map_smul]
  change ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) •
    (((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) •
      pekarCutoffResponseOperator L (pekarCutoffComplexBasis L i.val)) = _
  rw [pekarCutoffComplexBasis_eigenvector, smul_smul, smul_smul]
  have hc : ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) *
      (((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ : ℂ) *
        (pekarCutoffResponseWeight L i.val : ℂ)) = 1 := by
    exact_mod_cast inverse_sqrt_square_weight i.property
  rw [mul_assoc, hc, one_smul]

theorem pekarCutoffModeSobolev_weighted_norm_sq (L : ℝ) (i : PekarPositiveCutoffModeIndex L) :
    pekarCutoffResponseWeight L i.val * ‖pekarCutoffModeSobolev L i‖^2 =
      ‖pekarCutoffAdjointResponseSobolev L (pekarCutoffResponseSingularVector L i)‖^2 := by
  rw [pekarCutoffModeSobolev, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  have hi := inverse_sqrt_square_weight i.property
  calc
    _ = ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ *
        ((Real.sqrt (pekarCutoffResponseWeight L i.val))⁻¹ * pekarCutoffResponseWeight L i.val)) *
      ‖pekarCutoffAdjointResponseSobolev L (pekarCutoffResponseSingularVector L i)‖^2 := by ring
    _ = _ := by rw [hi, one_mul]

theorem pekarCutoffModeSobolev_weighted_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (fun i : PekarPositiveCutoffModeIndex L =>
        pekarCutoffResponseWeight L i.val * ‖pekarCutoffModeSobolev L i‖^2) ∧
      (∑' i : PekarPositiveCutoffModeIndex L,
        pekarCutoffResponseWeight L i.val * ‖pekarCutoffModeSobolev L i‖^2) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffAdjointResponseSobolev_columns
  refine ⟨C,hC,fun L hL => ?_⟩
  simpa only [pekarCutoffModeSobolev_weighted_norm_sq] using
    h L hL (PekarPositiveCutoffModeIndex L) (pekarCutoffResponseSingularVector L)
      (pekarCutoffResponseSingularVector_orthonormal L)

theorem pekarCutoffModeSobolev_gradient_norm_sq_le (L : ℝ) (i : PekarPositiveCutoffModeIndex L) :
    sobolevGradientNorm (pekarCutoffModeSobolev L i)^2 ≤ ‖pekarCutoffModeSobolev L i‖^2 := by
  have he := sobolevOrderOne_norm_sq (pekarCutoffModeSobolev L i)
  nlinarith [sq_nonneg ‖(pekarCutoffModeSobolev L i).val (SobolevMultiIndex.zero 1)‖]

/-- The actual weighted one-particle kinetic trace is O(L), with a uniform
constant and every positive response multiplicity counted. -/
theorem pekarCutoffModeSobolev_weighted_gradient_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (fun i : PekarPositiveCutoffModeIndex L =>
        pekarCutoffResponseWeight L i.val * sobolevGradientNorm (pekarCutoffModeSobolev L i)^2) ∧
      (∑' i : PekarPositiveCutoffModeIndex L,
        pekarCutoffResponseWeight L i.val * sobolevGradientNorm (pekarCutoffModeSobolev L i)^2) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffModeSobolev_weighted_columns
  refine ⟨C,hC,fun L hL => ?_⟩
  have hcol := h L hL
  have hle (i : PekarPositiveCutoffModeIndex L) := mul_le_mul_of_nonneg_left
    (pekarCutoffModeSobolev_gradient_norm_sq_le L i) i.property.le
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg i.property.le (sq_nonneg _)) hle hcol.1
  exact ⟨hs,(hs.tsum_le_tsum hle hcol.1).trans hcol.2⟩

theorem pekarCutoffModeSobolev_weighted_gradient_finite :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ s : Finset (PekarPositiveCutoffModeIndex L),
      (∑ i ∈ s, pekarCutoffResponseWeight L i.val *
        sobolevGradientNorm (pekarCutoffModeSobolev L i)^2) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffModeSobolev_weighted_gradient_columns
  refine ⟨C,hC,fun L hL s => ?_⟩
  exact ((h L hL).1.sum_le_tsum s
    (fun i _ => mul_nonneg i.property.le (sq_nonneg _))).trans (h L hL).2

end Spatial.Analysis
