import ExcitationUpperBound.Trial.Electron.ElectronLocalizationMomentumDomination

/-! The accepted finite-product form core converges in each original coordinate
momentum graph, by the exact radial-momentum domination. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

private def electronFormMomentumInput (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain :=
  ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩

private lemma electronFormMomentumInput_val (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    (electronFormMomentumInput j u).val = u.val := rfl

private lemma electronFormMomentumInput_action_sub (j : Fin 3) (u v : Spatial.Bosons.FreeFormDomain) :
    momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j (u-v)) =
      momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j u) -
        momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j v) := by
  let A := momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
  have h : electronFormMomentumInput j (u-v) =
      electronFormMomentumInput j u - electronFormMomentumInput j v := by
    apply Subtype.ext
    rfl
  rw [h]
  exact A.toFun.map_sub _ _

private lemma electronFormMomentumInput_action_bound (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j u)‖ ≤ ‖u‖ := by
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

/-- Exact finite-product sequence from the accepted form core, converging in
all coordinate momentum graph actions of original ElectronPhononSpace. -/
theorem electronLocalization_finiteFormCore_momentum_sequence (u : Spatial.Bosons.FreeFormDomain) :
    ∃ v : ℕ → Spatial.Bosons.FreeFormDomain,
      (∀ n, v n ∈ smoothFiniteFormCore) ∧
      Tendsto v atTop (𝓝 u) ∧
      ∀ j : Fin 3,
        Tendsto (fun n => momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
          (electronFormMomentumInput j (v n))) atTop
          (𝓝 (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j u))) := by
  obtain ⟨v, hv, hlim⟩ := smoothFiniteFormCore_sequence u
  refine ⟨v, hv, hlim, ?_⟩
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero : Tendsto (fun n => ‖v n-u‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  have hb (n : ℕ) :
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j (v n)) -
        momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (electronFormMomentumInput j u)‖ ≤ ‖v n-u‖ := by
    rw [← electronFormMomentumInput_action_sub]
    exact electronFormMomentumInput_action_bound j (v n-u)
  exact squeeze_zero (fun _ => norm_nonneg _) hb hzero

end Spatial.Analysis
