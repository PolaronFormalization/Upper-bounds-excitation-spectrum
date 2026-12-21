import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticFullGraph

/-! Exact integrated coordinate kinetic IMS for every actual free-form-domain
state, with the center derivative constructed in original ElectronPhononSpace. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

private def fullIMSMomentumInput (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain :=
  ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩

private lemma fullIMSMomentumInput_action_sub (j : Fin 3) (u v : Spatial.Bosons.FreeFormDomain) :
    momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j (u-v)) =
      momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j u) -
        momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j v) := by
  let A := momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
  have h : fullIMSMomentumInput j (u-v) =
      fullIMSMomentumInput j u - fullIMSMomentumInput j v := by
    apply Subtype.ext
    rfl
  rw [h]
  exact A.toFun.map_sub _ _

private lemma fullIMSMomentumInput_action_bound (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j u)‖ ≤ ‖u‖ := by
  have h₁ := (electronLocalization_form_momentum_domination j u).choose_spec
  have h₂ := freeForm_norm_identity u
  have h₂' : ‖freeMomentumModulus
      ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    dsimp only at h₂
    nlinarith [sq_nonneg ‖u.val‖,
      sq_nonneg ‖freeRootNumber
        ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖]
  have hnorm : ‖freeMomentumModulus
      ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂'
  exact h₁.trans hnorm

private lemma fullIMSMomentumInput_action_tendsto (j : Fin 3)
    {v : ℕ → Spatial.Bosons.FreeFormDomain} {u : Spatial.Bosons.FreeFormDomain}
    (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
      (fullIMSMomentumInput j (v n))) atTop
      (𝓝 (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j u))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hb (n : ℕ) :
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j (v n)) -
        momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j u)‖ ≤ ‖v n-u‖ := by
    rw [← fullIMSMomentumInput_action_sub]
    exact fullIMSMomentumInput_action_bound j (v n-u)
  exact squeeze_zero (fun _ => norm_nonneg _) hb hzero

/-- The exact outer integrated coordinate kinetic IMS on the original
ElectronPhononSpace for every free-form-domain vector. -/
theorem electronLocalization_form_center_kinetic_IMS (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    ∃ d : Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) ∧
      ‖d‖ ^ 2 =
        ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j u)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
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
  have hgraph : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u.val, (-Complex.I) • d y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
    filter_upwards [hclosed, electronLocalizationCenterMass_ae L hL u.val,
      Lp.coeFn_smul (-Complex.I) d] with y hgr hm hs
    rw [hm, hs, Pi.smul_apply] at hgr
    exact hgr
  refine ⟨d, hgraph, ?_⟩
  have hMom := fullIMSMomentumInput_action_tendsto j hlim
  have hnormD : Tendsto (fun n => ‖dn n‖ ^ 2) atTop (𝓝 (‖d‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto d).comp hdlim
  have hnormM : Tendsto (fun n => ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
      (fullIMSMomentumInput j (v n))‖ ^ 2) atTop
      (𝓝 (‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        (fullIMSMomentumInput j u)‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hMom
  have hnormU : Tendsto (fun n => ‖(v n).val‖ ^ 2) atTop (𝓝 (‖u.val‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hunder
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  have hR : Tendsto (fun n =>
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (fullIMSMomentumInput j (v n))‖ ^ 2 +
        C * ‖(v n).val‖ ^ 2) atTop
      (𝓝 (‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        (fullIMSMomentumInput j u)‖ ^ 2 + C * ‖u.val‖ ^ 2)) :=
    hnormM.add (hnormU.const_mul C)
  have heq (n : ℕ) : ‖dn n‖ ^ 2 =
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        (fullIMSMomentumInput j (v n))‖ ^ 2 + C * ‖(v n).val‖ ^ 2 :=
    electronLocalizationFiniteFormCenterDerivative_norm_sq_any L hL j (v n) (hv n)
      (fullIMSMomentumInput j (v n)).property
  exact tendsto_nhds_unique (hnormD.congr' (Eventually.of_forall heq)) hR

/-- The full-domain IMS identity with any actual coordinate momentum-domain
witness; its value is independent of that proof. -/
theorem electronLocalization_form_center_kinetic_IMS_any (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain)
    (hj : u.val ∈ (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain) :
    ∃ d : Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) ∧
      ‖d‖ ^ 2 =
        ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j ⟨u.val, hj⟩‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨d, hgraph, hnorm⟩ := electronLocalization_form_center_kinetic_IMS L hL j u
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph (fullIMSMomentumInput j u))
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph ⟨u.val, hj⟩) rfl
  refine ⟨d, hgraph, ?_⟩
  rw [heq] at hnorm
  exact hnorm


end Spatial.Analysis
