import ExcitationUpperBound.Pekar.Decay.ExponentialComparison
import ExcitationUpperBound.Pekar.EulerEquation
import ExcitationUpperBound.Analysis.Sobolev.SobolevPositivePart

/-! Exact positive-part pairings on the original real H¹ graph, for the
Pekar exterior barrier comparison. No derivative or trace hypothesis is added. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma sobolevPositivePart_zeroth_if_ae (f : SobolevRealWeakSpace 1) :
    (sobolevPositivePart f).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      fun x => if 0 < (f.val (SobolevMultiIndex.zero 1) x).re then
        f.val (SobolevMultiIndex.zero 1) x else 0 := by
  filter_upwards [sobolevPositivePart_zeroth_ae f,
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)] with x hp hi
  rw [hp]
  by_cases hx : 0 < (f.val (SobolevMultiIndex.zero 1) x).re
  · rw [if_pos hx, max_eq_left hx.le]
    apply Complex.ext <;> simp [hi]
  · rw [if_neg hx, max_eq_right (le_of_not_gt hx)]
    exact Complex.ofReal_zero

lemma sobolevPositivePart_value_inner_self (f : SobolevRealWeakSpace 1) :
    ⟪f.val (SobolevMultiIndex.zero 1),
      (sobolevPositivePart f).val (SobolevMultiIndex.zero 1)⟫_ℂ =
    ⟪(sobolevPositivePart f).val (SobolevMultiIndex.zero 1),
      (sobolevPositivePart f).val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sobolevPositivePart_zeroth_if_ae f] with x hx
  rw [hx]
  split_ifs <;> simp

lemma sobolevPositivePart_first_inner_self (f : SobolevRealWeakSpace 1) (j : Fin 3) :
    ⟪f.val (sobolevFirstIndex j), (sobolevPositivePart f).val (sobolevFirstIndex j)⟫_ℂ =
    ⟪(sobolevPositivePart f).val (sobolevFirstIndex j),
      (sobolevPositivePart f).val (sobolevFirstIndex j)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sobolevPositivePart_first_ae f j] with x hx
  rw [hx]
  split_ifs <;> simp

lemma sobolevPositivePart_gradient_inner_self (f : SobolevRealWeakSpace 1) :
    ⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex f),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex (sobolevPositivePart f))⟫_ℂ =
    ⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex (sobolevPositivePart f)),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex (sobolevPositivePart f))⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sobolevGradientCLM_apply, SobolevRealWeakSpace.toComplex_coordinate]
  exact sobolevPositivePart_first_inner_self f j

lemma sobolevPositivePart_value_inner_re (f : SobolevRealWeakSpace 1) :
    (⟪f.val (SobolevMultiIndex.zero 1),
      (sobolevPositivePart f).val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      ‖(sobolevPositivePart f).val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  rw [sobolevPositivePart_value_inner_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ)
    ((sobolevPositivePart f).val (SobolevMultiIndex.zero 1) : Spatial.OnePhonon)

lemma sobolevPositivePart_gradient_inner_re (f : SobolevRealWeakSpace 1) :
    (⟪sobolevGradientCLM (SobolevRealWeakSpace.toComplex f),
      sobolevGradientCLM (SobolevRealWeakSpace.toComplex (sobolevPositivePart f))⟫_ℂ).re =
      ‖sobolevGradientCLM (SobolevRealWeakSpace.toComplex (sobolevPositivePart f))‖ ^ 2 := by
  rw [sobolevPositivePart_gradient_inner_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ)
    (sobolevGradientCLM (SobolevRealWeakSpace.toComplex (sobolevPositivePart f)) :
      PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon))

end Spatial.Analysis
