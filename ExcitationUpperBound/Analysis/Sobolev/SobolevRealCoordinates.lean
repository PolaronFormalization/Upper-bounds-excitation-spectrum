import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph

/-! Canonical complex-graph inclusion and actual real representatives of the
existing fixed-conjugation real Sobolev graph. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def SobolevRealWeakSpace.toComplex {m : ℕ} (g : SobolevRealWeakSpace m) :
    SobolevWeakSpace m :=
  ⟨g.val, ((mem_sobolevRealWeakGraph_iff g.val).mp g.property).1⟩

@[simp] lemma SobolevRealWeakSpace.toComplex_coordinate {m : ℕ}
    (g : SobolevRealWeakSpace m) (β : SobolevMultiIndex m) :
    (SobolevRealWeakSpace.toComplex g).val β = g.val β := rfl

@[simp] lemma SobolevRealWeakSpace.norm_toComplex {m : ℕ}
    (g : SobolevRealWeakSpace m) : ‖SobolevRealWeakSpace.toComplex g‖ = ‖g‖ := rfl

theorem SobolevRealWeakSpace.coordinate_ae_real {m : ℕ}
    (g : SobolevRealWeakSpace m) (β : SobolevMultiIndex m) :
    ∀ᵐ x ∂volume, (g.val β x).im = 0 := by
  have hfix := ((mem_sobolevRealWeakGraph_iff g.val).mp g.property).2 β
  have hs := sobolevL2Conjugation_ae (g.val β)
  rw [hfix] at hs
  filter_upwards [hs] with x hx
  have hi := congrArg Complex.im hx
  change (g.val β x).im = -(g.val β x).im at hi
  linarith

end Spatial.Analysis
