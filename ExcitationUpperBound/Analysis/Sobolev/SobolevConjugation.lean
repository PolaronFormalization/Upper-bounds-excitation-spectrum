import ExcitationUpperBound.Analysis.Sobolev.SobolevSmoothChainRule
import Mathlib.Analysis.Complex.OperatorNorm
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

/-- Actual complex conjugation preserves the ORIGINAL weak H1 graph, with
conjugated weak derivatives. This is the proved smooth real chain rule. -/
theorem exists_sobolev_conjugate (g : SobolevWeakSpace 1) :
    ∃ v : SobolevWeakSpace 1,
      v.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => star (g.val (SobolevMultiIndex.zero 1) x)) ∧
      ∀ j : Fin 3, v.val (sobolevFirstIndex j) =ᵐ[volume]
        (fun x => star (g.val (sobolevFirstIndex j) x)) := by
  have hd (z : ℂ) : fderiv ℝ (fun w : ℂ => star w) z=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := Complex.conjCLE.fderiv
  obtain ⟨v,hv,hvd⟩ := exists_sobolev_smoothComposition
    (fun z : ℂ => star z) Complex.conjCLE.contDiff (by simp) 1
    (fun z => by rw [hd,Complex.conjCLE_norm]; norm_num) g
  refine ⟨v,hv,?_⟩
  intro j
  filter_upwards [hvd j] with x hx
  rw [hd] at hx
  have hmap (w : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) w=star w := rfl
  exact hx.trans (hmap _)

/-- Conjugation on the existing weak graph; uniqueness follows from the
original zeroth-coordinate injection, so the choice introduces no new space. -/
def sobolevConjugate (g : SobolevWeakSpace 1) : SobolevWeakSpace 1 :=
  (exists_sobolev_conjugate g).choose

lemma sobolevConjugate_zeroth_ae (g : SobolevWeakSpace 1) :
    (sobolevConjugate g).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => star (g.val (SobolevMultiIndex.zero 1) x)) :=
  (exists_sobolev_conjugate g).choose_spec.1

lemma sobolevConjugate_first_ae (g : SobolevWeakSpace 1) (j : Fin 3) :
    (sobolevConjugate g).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => star (g.val (sobolevFirstIndex j) x)) :=
  (exists_sobolev_conjugate g).choose_spec.2 j

lemma sobolevConjugate_zeroth (g : SobolevWeakSpace 1) :
    (sobolevConjugate g).val (SobolevMultiIndex.zero 1)=
      sobolevL2Conjugation (g.val (SobolevMultiIndex.zero 1)) :=
  Lp.ext ((sobolevConjugate_zeroth_ae g).trans (sobolevL2Conjugation_ae _).symm)

lemma sobolevConjugate_first (g : SobolevWeakSpace 1) (j : Fin 3) :
    (sobolevConjugate g).val (sobolevFirstIndex j)=sobolevL2Conjugation (g.val (sobolevFirstIndex j)) :=
  Lp.ext ((sobolevConjugate_first_ae g j).trans (sobolevL2Conjugation_ae _).symm)

lemma sobolevConjugate_involutive : Function.Involutive sobolevConjugate := by
  intro g
  apply sobolevWeakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [sobolevConjugate_zeroth_ae (sobolevConjugate g),
    sobolevConjugate_zeroth_ae g] with x h1 h2
  rw [h1,h2,star_star]

end Spatial.Analysis
