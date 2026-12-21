import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph

/-! Strong limits of all the finitely many original weak-graph coordinates
remain in that graph and give strong convergence in its Sobolev norm. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- Coordinatewise strong L² convergence is strong convergence in the actual
finite Hilbert product, with no additional boundedness assumption. -/
theorem sobolevAmbient_tendsto_of_coordinates {m : ℕ}
    (g : ℕ → SobolevAmbient m) (v : SobolevMultiIndex m → Spatial.OnePhonon)
    (hv : ∀ β, Tendsto (fun n => g n β) atTop (𝓝 (v β))) :
    Tendsto g atTop (𝓝 (WithLp.toLp 2 v)) := by
  have ht := ((PiLp.continuous_toLp 2
    (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)).tendsto v).comp
      (tendsto_pi_nhds.mpr hv)
  exact ht

/-- Closedness of the existing weak graph supplies the actual limit and
strong Hᵐ convergence from its individual strong L² coordinate limits. -/
theorem exists_sobolevWeakSpace_coordinate_limit {m : ℕ}
    (g : ℕ → SobolevWeakSpace m) (v : SobolevMultiIndex m → Spatial.OnePhonon)
    (hv : ∀ β, Tendsto (fun n => (g n).val β) atTop (𝓝 (v β))) :
    ∃ f : SobolevWeakSpace m, (∀ β, f.val β = v β) ∧ Tendsto g atTop (𝓝 f) := by
  have ht := sobolevAmbient_tendsto_of_coordinates (fun n => (g n).val) v hv
  have hmem : WithLp.toLp 2 v ∈ sobolevWeakGraph m :=
    (isClosed_sobolevWeakGraph m).mem_of_tendsto ht
      (Eventually.of_forall (fun n => (g n).property))
  refine ⟨⟨WithLp.toLp 2 v, hmem⟩, fun _ => rfl, ?_⟩
  exact tendsto_subtype_rng.mpr ht

end Spatial.Analysis
