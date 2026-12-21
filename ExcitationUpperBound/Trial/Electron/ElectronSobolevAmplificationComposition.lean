import ExcitationUpperBound.Analysis.LocalizedFieldSandwich

/-! Exact composition of actual electron Sobolev amplifications, together
with the rank-one ground-state projector and its number-graph tensor action. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem electronSobolevAmplification_comp (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    (electronSobolevAmplification b T).comp (electronOperatorAmplification b A) =
      electronSobolevAmplification b (T.comp A) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply PiLp.ext
  intro β
  change electronOperatorAmplification b ((sobolevCoordinateCLM 1 β).comp T)
      (electronOperatorAmplification b A f) =
    electronOperatorAmplification b ((sobolevCoordinateCLM 1 β).comp (T.comp A)) f
  rw [← ContinuousLinearMap.comp_apply, ← electronOperatorAmplification_comp,
    ContinuousLinearMap.comp_assoc]

theorem residualElectronSobolev_norm_le_sum (g : ResidualElectronSobolevSpace H) :
    ‖g‖ ≤ ∑ β : SobolevMultiIndex 1, ‖g.val β‖ := by
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun β : SobolevMultiIndex 1 => ‖g.val β‖)
    (fun β _ => norm_nonneg _)
  rw [← residualElectronSobolevSpace_norm_sq] at hs
  have hn : 0 ≤ ∑ β : SobolevMultiIndex 1, ‖g.val β‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [norm_nonneg g]

/-- A fixed finite-coordinate bound; no dimension or radius parameter is
hidden in this amplification estimate. -/
theorem electronSobolevAmplification_norm_le (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    ‖electronSobolevAmplification b T‖ ≤ (Fintype.card (SobolevMultiIndex 1) : ℝ) * ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  calc
    _ ≤ ∑ β : SobolevMultiIndex 1, ‖(electronSobolevAmplification b T f).val β‖ :=
      residualElectronSobolev_norm_le_sum _
    _ ≤ ∑ _β : SobolevMultiIndex 1, ‖T‖ * ‖f‖ := by
      apply Finset.sum_le_sum
      intro β _
      exact (electronSobolevAmplification_component_norm_le b T f β).trans
        (mul_le_mul_of_nonneg_right (((sobolevCoordinateCLM 1 β).opNorm_comp_le T).trans
          (mul_le_of_le_one_left (norm_nonneg T) (sobolevCoordinateCLM_norm_le 1 β)))
            (norm_nonneg f))
    _ = _ := by simp; ring

/-- The actual rank-one electron projector, lifted to the original H¹ graph. -/
def sobolevRankOneProjector (u : SobolevWeakSpace 1) :
    Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  (innerSL ℂ (u.val (SobolevMultiIndex.zero 1))).smulRight u

theorem sobolevRankOneProjector_value_apply (u : SobolevWeakSpace 1)
    (f : Spatial.OnePhonon) :
    electronSobolevValueOperator (sobolevRankOneProjector u) f =
      ⟪u.val (SobolevMultiIndex.zero 1), f⟫_ℂ • u.val (SobolevMultiIndex.zero 1) := rfl

theorem sobolevRankOneProjector_value_self (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2 = 1) :
    electronSobolevValueOperator (sobolevRankOneProjector u)
      (u.val (SobolevMultiIndex.zero 1)) = u.val (SobolevMultiIndex.zero 1) := by
  have hn : ‖u.val (SobolevMultiIndex.zero 1)‖ = 1 := by
    nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  rw [sobolevRankOneProjector_value_apply, inner_self_eq_norm_sq_to_K, hn]
  simp

private theorem halfExponent_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) halfExponent_nonneg
local notation "FG" => Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector (1/2) halfExponent_nonneg
local notation "NU" => numberGraphBochnerUnitary
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) halfExponent_nonneg

theorem electronNumberGraphAmplification_tensor (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon)
    (f : Spatial.OnePhonon) (Γ : FG) :
    electronNumberGraphAmplification b A
      (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg f Γ) =
        weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg (A f) Γ := by
  change NU (electronOperatorAmplification (electronNumberGraphBasis b) A
      ((NU).symm (NU (tensorEmbedding volume f Γ)))) =
    NU (tensorEmbedding volume (A f) Γ)
  rw [LinearIsometryEquiv.symm_apply_apply, electronOperatorAmplification_tensor]

theorem electronNumberGraphAmplification_groundTensor
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2 = 1) (Γ : FG) :
    electronNumberGraphAmplification b (electronSobolevValueOperator (sobolevRankOneProjector u))
      (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
        (u.val (SobolevMultiIndex.zero 1)) Γ) =
      weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
        (u.val (SobolevMultiIndex.zero 1)) Γ := by
  rw [electronNumberGraphAmplification_tensor, sobolevRankOneProjector_value_self u hmass]

end Spatial.Analysis
