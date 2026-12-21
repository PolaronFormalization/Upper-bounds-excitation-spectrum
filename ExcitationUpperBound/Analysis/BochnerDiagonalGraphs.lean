import StrongCoupling.Spatial.Fock.Bochner
noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

/-- Exact ORIGINAL Bochner diagonal graph, with its actual output rather
than only an existential domain witness. -/
theorem bochnerDiagonal_graph_iff_ae (a : ℕ → ℝ) (U V : BochnerFock μ E) :
    (U,V) ∈ (bochnerDiagonal μ E a).graph ↔
      ∀ᵐ x ∂μ, (U x,V x) ∈ (Spatial.Bosons.scalarDiagonal E a).graph := by
  constructor
  · intro h
    obtain ⟨u,hu,hv⟩ := (bochnerDiagonal μ E a).mem_graph_iff.mp h
    have hc := bochnerDiagonal_coordinates μ E a u
    rw [hu,hv] at hc
    exact hc.mono (fun x hx => (Spatial.Bosons.scalarDiagonal_graph_iff E a (U x,V x)).mpr hx)
  · intro h
    have hU := (bochnerDiagonal_domain_iff_graph μ E a U).mpr ⟨V,h⟩
    have hc := bochnerDiagonal_coordinates μ E a ⟨U,hU⟩
    have hv := h.mono (fun x hx => (Spatial.Bosons.scalarDiagonal_graph_iff E a (U x,V x)).mp hx)
    have he : bochnerDiagonal μ E a ⟨U,hU⟩=V := by
      apply Lp.ext
      filter_upwards [hc,hv] with x hx hy
      apply lp.ext
      funext n
      exact (hx n).trans (hy n).symm
    exact (bochnerDiagonal μ E a).mem_graph_iff.mpr ⟨⟨U,hU⟩,rfl,he⟩

end Spatial.Bosons
