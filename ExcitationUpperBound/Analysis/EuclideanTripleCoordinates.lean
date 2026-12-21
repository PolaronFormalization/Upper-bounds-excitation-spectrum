module
public import StrongCoupling.Spatial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-! The standard measure-preserving identification of three real coordinates
with the project's existing Euclidean space. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology
namespace Spatial.Analysis

/-- Three ordinary scalar coordinates bundled in the existing Euclidean carrier. -/
def euclideanTripleEquiv : (ℝ × (ℝ × ℝ)) ≃ᵐ Spatial.EuclideanSpace3 where
  toFun t := WithLp.toLp 2 ![t.1, t.2.1, t.2.2]
  invFun p := (p 0, (p 1, p 2))
  left_inv t := by rcases t with ⟨r, u, θ⟩; rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    apply Continuous.measurable
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  measurable_invFun :=
    (EuclideanSpace.proj 0 : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous.measurable.prodMk
      ((EuclideanSpace.proj 1 : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous.measurable.prodMk
        (EuclideanSpace.proj 2 : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous.measurable)

@[simp] lemma euclideanTripleEquiv_apply_zero (t : ℝ × (ℝ × ℝ)) :
    euclideanTripleEquiv t 0 = t.1 := rfl

@[simp] lemma euclideanTripleEquiv_apply_one (t : ℝ × (ℝ × ℝ)) :
    euclideanTripleEquiv t 1 = t.2.1 := rfl

@[simp] lemma euclideanTripleEquiv_apply_two (t : ℝ × (ℝ × ℝ)) :
    euclideanTripleEquiv t 2 = t.2.2 := rfl

lemma measurePreserving_euclideanTripleEquiv :
    MeasurePreserving euclideanTripleEquiv
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure Spatial.EuclideanSpace3) := by
  have hfirst := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hsecond := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  have hcoords : MeasurePreserving (fun p : Fin 3 → ℝ => (p 0, (p 1, p 2)))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    convert hsecond.comp hfirst using 1
    funext p
    rfl
  have hback : MeasurePreserving euclideanTripleEquiv.symm
      (volume : Measure Spatial.EuclideanSpace3) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    convert hcoords.comp (PiLp.volume_preserving_ofLp (Fin 3)) using 1
    funext p
    rfl
  simpa only [MeasurableEquiv.symm_symm] using
    (MeasurePreserving.symm euclideanTripleEquiv.symm hback)


end Spatial.Analysis
