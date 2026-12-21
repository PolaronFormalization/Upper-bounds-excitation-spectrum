import ExcitationUpperBound.Analysis.ConstantPhysicalFieldBound
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem physicalBoundedDensityOnNumber_value_congr (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U V : Spatial.Bosons.physicalNumberOperator.domain) (he : U.val = V.val) :
    physicalBoundedDensityOnNumber g hg C hC hb U = physicalBoundedDensityOnNumber g hg C hC hb V :=
  congrArg (amplify volume (boundedDensityMean g hg C hC hb))
    (Spatial.Bosons.physicalNumberOperator.mem_graph_snd_inj (Spatial.Bosons.physicalNumberOperator.mem_graph U)
      (Spatial.Bosons.physicalNumberOperator.mem_graph V) he)

/-- Quantitative centered-density bound on the actual original physical
space, with the exact source factors 2 and 8. No energy assumption is used. -/
theorem physicalDensity_centered_variance (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.physicalNumberOperator.domain) :
    ‖physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U) -
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • (constantWeylNumberInput f U).val‖ ^ 2 ≤
      C ^ 2 * (2 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 + 8 * ‖f‖ ^ 2 *
        (‖U.val‖ ^ 2 + ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := by
  let W := fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
  let c := ⟪f, boundedDensityTest g hg C hb f⟫_ℂ
  let D := physicalBoundedDensityOnNumber g hg C hC hb U
  let F := Spatial.Bosons.generalizedField (constantPhysicalFieldKernel (boundedDensityTest g hg C hb f))
    (fiberPhysicalNumberRootInput U)
  let R := fiberPhysicalNumberRootInput U
  let Z := ‖U.val‖ ^ 2 + ‖Spatial.Bosons.physicalNumberPower (1 / 2) R‖ ^ 2
  have hV : (constantWeylNumberInput f U).val = W U.val := rfl
  have hW := physicalBoundedDensityWeyl g hg C hC hb f U
  change W.symm (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U)) =
    D + F + c • U.val at hW
  have he : W.symm (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U) -
      c • (constantWeylNumberInput f U).val) = D + F := by
    rw [map_sub, map_smul, hV, LinearIsometryEquiv.symm_apply_apply]
    change W.symm (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U)) - c • U.val = _
    rw [hW]
    exact add_sub_cancel_right (D + F) (c • U.val)
  have hn := congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => ‖v‖ ^ 2) he
  simp only [LinearIsometryEquiv.norm_map] at hn
  have hD : ‖D‖ ^ 2 ≤ C ^ 2 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 := by
    have h := physicalBoundedDensityOnNumber_bound g hg C hC hb U
    have hs := (sq_le_sq₀ (norm_nonneg D) (mul_nonneg hC (norm_nonneg _))).mpr h
    simpa only [mul_pow] using hs
  have ht : ‖boundedDensityTest g hg C hb f‖ ^ 2 ≤ C ^ 2 * ‖f‖ ^ 2 := by
    have h := boundedDensityTest_bound g hg C hC hb f
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f))).mpr h
    simpa only [mul_pow] using hs
  have hF : ‖F‖ ^ 2 ≤ 4 * C ^ 2 * ‖f‖ ^ 2 * Z := by
    have h := constantPhysicalField_norm_sq (boundedDensityTest g hg C hb f) R
    have hv : R.val = U.val := fiberPhysicalNumberRootInput_value U
    rw [hv] at h
    exact h.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4))
        (add_nonneg (sq_nonneg ‖U.val‖) (sq_nonneg ‖Spatial.Bosons.physicalNumberPower (1 / 2) R‖)))
  have hAdd : ‖D + F‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 + 2 * ‖F‖ ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg (D + F)) (add_nonneg (norm_nonneg D) (norm_nonneg F))).mpr
      (norm_add_le D F)
    nlinarith [sq_nonneg (‖D‖ - ‖F‖)]
  calc
    _ = ‖D + F‖ ^ 2 := hn
    _ ≤ 2 * ‖D‖ ^ 2 + 2 * ‖F‖ ^ 2 := hAdd
    _ ≤ 2 * (C ^ 2 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2) +
        2 * (4 * C ^ 2 * ‖f‖ ^ 2 * Z) :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num))
        (mul_le_mul_of_nonneg_left hF (by norm_num))
    _ = _ := by dsimp only [Z]; ring

end Spatial.Analysis
