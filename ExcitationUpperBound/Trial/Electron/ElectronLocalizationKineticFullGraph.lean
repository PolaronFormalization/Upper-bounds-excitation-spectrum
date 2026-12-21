import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCenterMassL2

/-! The localized original electron–phonon vector lies in each actual momentum
graph at almost every center for every finite-energy form input. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

/-- Closed-graph extension of the finite-form center derivative to the actual
free-form domain. This has no UV or interaction transport premise. -/
theorem electronLocalization_form_center_momentum_graph (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    ∃ d : Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  obtain ⟨v, hv, hlim⟩ := smoothFiniteFormCore_sequence u
  obtain ⟨d, hdlim⟩ := electronLocalizationFiniteFormCenterDerivative_limit L hL j v u hv hlim
  let dn : ℕ → Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
    fun n => electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n)
  have hunder : Tendsto (fun n => (v n).val) atTop (𝓝 u.val) := by
    have ht := (Spatial.Bosons.freeFormDomainInclusion.continuous.tendsto u).comp hlim
    change Tendsto (fun n => Spatial.Bosons.freeFormDomainInclusion (v n)) atTop
      (𝓝 (Spatial.Bosons.freeFormDomainInclusion u)) at ht
    simpa only [freeFormDomainInclusion_apply] using ht
  have ha : Tendsto (fun n => electronLocalizationCenterMass L hL (v n).val) atTop
      (𝓝 (electronLocalizationCenterMass L hL u.val)) :=
    electronLocalizationCenterMass_tendsto L hL hunder
  have hb : Tendsto (fun n => (-Complex.I) • dn n) atTop (𝓝 ((-Complex.I) • d)) :=
    hdlim.const_smul (-Complex.I)
  have hg (n : ℕ) : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalizationCenterMass L hL (v n).val y,
        ((-Complex.I) • dn n) y) ∈
          (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
    filter_upwards [electronLocalizationCenterMass_ae L hL (v n).val,
      electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j (v n) (hv n),
      Lp.coeFn_smul (-Complex.I) (dn n)] with y hm hgraph hs
    rw [hm, hs, Pi.smul_apply]
    exact hgraph
  have hclosed := electronLocalization_center_L2_graph_closed j ha hb hg
  refine ⟨d, ?_⟩
  filter_upwards [hclosed, electronLocalizationCenterMass_ae L hL u.val,
    Lp.coeFn_smul (-Complex.I) d] with y hgraph hm hs
  rw [hm, hs, Pi.smul_apply] at hgraph
  exact hgraph

end Spatial.Analysis
