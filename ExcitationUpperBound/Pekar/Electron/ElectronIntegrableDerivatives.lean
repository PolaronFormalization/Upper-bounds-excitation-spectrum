import ExcitationUpperBound.Analysis.IntegrableTranslationDerivatives
import ExcitationUpperBound.Pekar.Hessian.ResponseOperator
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap

/-!
# Integrable derivatives of the centered Pekar electron

Every ordinary derivative of the actual centered minimizer belongs to
Bochner L¹. Translation differentiates these L¹ classes in the ordinary
coordinate directions, with no assumed Sobolev-to-L¹ bridge.
-/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Filter
open scoped Topology ContDiff

/-- A fixed positive decay rate below the proved electron threshold. -/
def pekarElectronDecayRate : ℝ := Real.sqrt (-3 * pekarMassEnergy 1) / 2

theorem pekarElectronDecayRate_pos : 0 < pekarElectronDecayRate := by
  apply half_pos
  apply Real.sqrt_pos.mpr
  linarith [pekarMassEnergy_one_neg]

theorem pekarElectronDecayRate_lt :
    pekarElectronDecayRate < Real.sqrt (-3 * pekarMassEnergy 1) := by
  apply half_lt_self
  apply Real.sqrt_pos.mpr
  linarith [pekarMassEnergy_one_neg]

theorem pekarElectronWord_exponential_bound (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3,
      ‖coordinateWordDerivative w pekarCenteredRepresentative x‖ ≤
        C * Real.exp (-pekarElectronDecayRate * ‖x‖) :=
  (pekarCenteredRepresentative_exponential_decay
    pekarElectronDecayRate_pos pekarElectronDecayRate_lt).1 w

theorem pekarElectronWord_integrable (w : List (Fin 3)) :
    Integrable (coordinateWordDerivative w pekarCenteredRepresentative) volume := by
  obtain ⟨C, _, hC⟩ := pekarElectronWord_exponential_bound w
  apply ((integrable_spatial_exp_neg_norm pekarElectronDecayRate_pos).const_mul C).mono'
    (coordinateWordDerivative_contDiff_infty _
      pekarCenteredRepresentative_contDiff w).continuous.aestronglyMeasurable
  exact Eventually.of_forall hC

/-- The ordinary line derivative, with the declared positive translation convention. -/
theorem pekarElectronWord_line_hasDerivAt
    (w : List (Fin 3)) (j : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => coordinateWordDerivative w pekarCenteredRepresentative
        (x + s • momentumAxis j))
      (coordinateWordDerivative (j :: w) pekarCenteredRepresentative
        (x + t • momentumAxis j)) t := by
  have hf := (coordinateWordDerivative_contDiff_infty _
    pekarCenteredRepresentative_contDiff w).differentiable (by simp)
  have hline := ((hasDerivAt_id t).smul_const (momentumAxis j)).const_add x
  have h := (hf (x + t • momentumAxis j)).hasFDerivAt.comp_hasDerivAt t hline
  convert! h using 1 <;>
    simp only [Function.comp_def, id_eq, one_smul, coordinateWordDerivative, List.map_cons,
      ContDiff.directionWordDerivative]

/-- The same exponential bound dominates all sufficiently small translates. -/
theorem pekarElectronWord_local_translation_bound (w : List (Fin 3)) (j : Fin 3) :
    ∃ B : Spatial.EuclideanSpace3 → ℝ, Integrable B volume ∧
      ∀ x (t : ℝ), |t| < 1 →
        ‖coordinateWordDerivative w pekarCenteredRepresentative
          (x + t • momentumAxis j)‖ ≤ B x := by
  obtain ⟨C, hC, h⟩ := pekarElectronWord_exponential_bound w
  let a := pekarElectronDecayRate
  refine ⟨fun x => (C * Real.exp a) * Real.exp (-a * ‖x‖),
    (integrable_spatial_exp_neg_norm pekarElectronDecayRate_pos).const_mul
      (C * Real.exp a), ?_⟩
  intro x t ht
  have hn : ‖x‖ ≤ ‖x + t • momentumAxis j‖ + |t| := by
    have hn := norm_sub_le (x + t • momentumAxis j) (t • momentumAxis j)
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      momentumAxis_norm, mul_one] using hn
  have ha : 0 < a := pekarElectronDecayRate_pos
  have he : -a * ‖x + t • momentumAxis j‖ ≤ a + -a * ‖x‖ := by nlinarith
  calc
    ‖coordinateWordDerivative w pekarCenteredRepresentative (x + t • momentumAxis j)‖
        ≤ C * Real.exp (-a * ‖x + t • momentumAxis j‖) := h _
    _ ≤ C * Real.exp (a + -a * ‖x‖) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC
    _ = (C * Real.exp a) * Real.exp (-a * ‖x‖) := by rw [Real.exp_add, mul_assoc]

/-- The actual L¹ class of an ordinary electron derivative. -/
def pekarElectronWordL1 (w : List (Fin 3)) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_one_iff_integrable.mpr (pekarElectronWord_integrable w)).toLp
    (coordinateWordDerivative w pekarCenteredRepresentative)

theorem pekarElectronWordL1_ae (w : List (Fin 3)) :
    pekarElectronWordL1 w =ᵐ[volume] coordinateWordDerivative w pekarCenteredRepresentative :=
  MemLp.coeFn_toLp _

/-- Strong L¹ translation differentiation for every ordinary derivative
of the fixed, physical centered Pekar minimizer. -/
theorem pekarElectronWordL1_translation_hasDerivAt (w : List (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => bochnerTranslationL1 (t • momentumAxis j)
      (pekarElectronWordL1 w)) (pekarElectronWordL1 (j :: w)) 0 := by
  obtain ⟨B, hB, hbound⟩ := pekarElectronWord_local_translation_bound (j :: w) j
  exact integrable_translation_hasDerivAt _ _ _ B
    (pekarElectronWord_integrable w) (pekarElectronWord_integrable (j :: w)) hB
    (pekarElectronWord_line_hasDerivAt w j) hbound

end Spatial.Analysis
