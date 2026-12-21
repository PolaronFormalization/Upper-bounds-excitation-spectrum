import ExcitationUpperBound.Analysis.HalfSpaceCutoffConvergence
import ExcitationUpperBound.Analysis.Radial.OddBoundaryCutoffError
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual compact tests cut off away from the half-space boundary, together
with their pointwise and canonical L² product rules. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

def compactHalfSpaceCutoff (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (φ : CompactSchwartzTest) : CompactSchwartzTest :=
  CompactSchwartzTest.ofFunction (fun x => halfSpaceBoundaryCutoff n ε x • φ.val x)
    (by simpa only [Pi.smul_def'] using
      (halfSpaceBoundaryCutoff_contDiff n ε).smul (φ.val.smooth (⊤ : ℕ∞)))
    (by simpa only [Pi.smul_def'] using
      (φ.property.smul_left (f := halfSpaceBoundaryCutoff n ε)))

@[simp] lemma compactHalfSpaceCutoff_apply (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (compactHalfSpaceCutoff n ε φ).val x = halfSpaceBoundaryCutoff n ε x • φ.val x := rfl

lemma tsupport_compactHalfSpaceCutoff_subset_test (n : Spatial.EuclideanSpace3)
    (ε : ℝ) (φ : CompactSchwartzTest) :
    tsupport (compactHalfSpaceCutoff n ε φ).val ⊆ tsupport φ.val :=
  tsupport_smul_subset_right (halfSpaceBoundaryCutoff n ε) φ.val

/-- The closed support lies at least ε inside the positive half-space. -/
lemma tsupport_compactHalfSpaceCutoff_subset (n : Spatial.EuclideanSpace3)
    {ε : ℝ} (hε : 0 < ε) (φ : CompactSchwartzTest) :
    tsupport (compactHalfSpaceCutoff n ε φ).val ⊆
      {x : Spatial.EuclideanSpace3 | ε ≤ ⟪n, x⟫_ℝ} := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    have hz := halfSpaceBoundaryCutoff_eq_zero n x hε (le_of_not_ge hnot)
    apply hx
    change halfSpaceBoundaryCutoff n ε x • φ.val x = 0
    rw [hz, zero_smul]
  · exact isClosed_le continuous_const (innerSL ℝ n).continuous

lemma tsupport_compactHalfSpaceCutoff_subset_positive (n : Spatial.EuclideanSpace3)
    {ε : ℝ} (hε : 0 < ε) (φ : CompactSchwartzTest) :
    tsupport (compactHalfSpaceCutoff n ε φ).val ⊆ affinePositiveHalfSpace n 0 := by
  intro x hx
  exact hε.trans_le (tsupport_compactHalfSpaceCutoff_subset n hε φ hx)

lemma coordinateDerivative_compactHalfSpaceCutoff_apply
    (n : Spatial.EuclideanSpace3) (ε : ℝ) (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (CompactSchwartzTest.coordinateDerivative j (compactHalfSpaceCutoff n ε φ)).val x =
      halfSpaceBoundaryCutoff n ε x • (CompactSchwartzTest.coordinateDerivative j φ).val x +
        oddBoundaryCutoffError n ε j φ x := by
  change fderiv ℝ (fun y => halfSpaceBoundaryCutoff n ε y • φ.val y) x (momentumAxis j) = _
  rw [fderiv_fun_smul
    ((halfSpaceBoundaryCutoff_contDiff n ε).differentiable (by simp)).differentiableAt
    φ.val.differentiableAt]
  rfl

lemma toLp_compactHalfSpaceCutoff (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (φ : CompactSchwartzTest) :
    CompactSchwartzTest.toLp 2 (compactHalfSpaceCutoff n ε φ) =
      halfSpaceBoundaryCutoffLp n ε (CompactSchwartzTest.toLp 2 φ) := by
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae 2 (compactHalfSpaceCutoff n ε φ),
    halfSpaceBoundaryCutoffLp_ae n ε (CompactSchwartzTest.toLp 2 φ),
    CompactSchwartzTest.toLp_ae 2 φ] with x hcut hlp hφ
  rw [hcut, hlp, hφ]
  rfl

lemma toLp_coordinateDerivative_compactHalfSpaceCutoff
    (n : Spatial.EuclideanSpace3) (ε : ℝ) (φ : CompactSchwartzTest) (j : Fin 3) :
    CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative j (compactHalfSpaceCutoff n ε φ)) =
      halfSpaceBoundaryCutoffLp n ε
          (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) +
        oddBoundaryCutoffErrorClass n ε j φ := by
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae 2
      (CompactSchwartzTest.coordinateDerivative j (compactHalfSpaceCutoff n ε φ)),
    halfSpaceBoundaryCutoffLp_ae n ε
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
    CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ),
    oddBoundaryCutoffErrorClass_ae n ε j φ,
    Lp.coeFn_add (halfSpaceBoundaryCutoffLp n ε
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)))
      (oddBoundaryCutoffErrorClass n ε j φ)] with x hd hc hφ he ha
  simp only [Pi.add_apply] at ha
  rw [hd, ha, hc, hφ, he]
  exact coordinateDerivative_compactHalfSpaceCutoff_apply n ε φ j x

end Spatial.Analysis
