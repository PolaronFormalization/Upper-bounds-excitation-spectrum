import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCenterGraphUnique

/-! The unique center-indexed L² kinetic derivative on the accepted finite-form
core, transported from its literal compact Fock representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private def finiteFormMomentumInput (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) :
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain :=
  ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩

private theorem finiteFormCenterDerivative_exists (L : ℝ) (hL : 0 < L) (j : Fin 3)
    (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∃ d : Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) ∧
      ‖d‖ ^ 2 =
        ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
          (finiteFormMomentumInput j u)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨f, hf, hs, he⟩ := electronLocalization_finiteFormCore_representative u hu
  let d := electronLocalizationCoreCenterDerivative L hL j hf hs
  refine ⟨d, ?_, ?_⟩
  · rw [he]
    exact electronLocalizationCoreCenterDerivative_graph_ae L hL j hf hs
  · obtain ⟨hj, hnorm⟩ := electronLocalizationCoreCenterDerivative_momentum_norm_sq L hL j hf hs
    have hgraph : (u.val, momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        (finiteFormMomentumInput j u)) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
      exact (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph
        (finiteFormMomentumInput j u)
    have hgraph' : (u.val, momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        ⟨compactFunctionL2 f hf.continuous hs, hj⟩) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
      rw [he]
      exact (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph
        ⟨compactFunctionL2 f hf.continuous hs, hj⟩
    have hact := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
      hgraph hgraph' rfl
    rw [he]
    exact hnorm.trans (by rw [hact])

/-- The actual finite-form core derivative, as a center-indexed L² vector. -/
def electronLocalizationFiniteFormCenterDerivative (L : ℝ) (hL : 0 < L) (j : Fin 3)
    (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (finiteFormCenterDerivative_exists L hL j u hu).choose

theorem electronLocalizationFiniteFormCenterDerivative_graph_ae (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u.val,
        (-Complex.I) • electronLocalizationFiniteFormCenterDerivative L hL j u hu y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph :=
  (finiteFormCenterDerivative_exists L hL j u hu).choose_spec.1

theorem electronLocalizationFiniteFormCenterDerivative_norm_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu‖ ^ 2 =
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j u)‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 :=
  (finiteFormCenterDerivative_exists L hL j u hu).choose_spec.2

/-- The chosen finite-form center derivative respects subtraction because the
actual momentum graph has a unique output at almost every center. -/
theorem electronLocalizationFiniteFormCenterDerivative_sub (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u v : Spatial.Bosons.FreeFormDomain)
    (hu : u ∈ smoothFiniteFormCore) (hv : v ∈ smoothFiniteFormCore) :
    electronLocalizationFiniteFormCenterDerivative L hL j (u-v)
      (smoothFiniteFormCore.sub_mem hu hv) =
      electronLocalizationFiniteFormCenterDerivative L hL j u hu -
        electronLocalizationFiniteFormCenterDerivative L hL j v hv := by
  let A := momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
  let du := electronLocalizationFiniteFormCenterDerivative L hL j u hu
  let dv := electronLocalizationFiniteFormCenterDerivative L hL j v hv
  have hdiff : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y (u-v).val, (-Complex.I) • (du-dv) y) ∈ A.graph := by
    filter_upwards [electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j u hu,
      electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j v hv,
      Lp.coeFn_sub du dv] with y hgu hgv hsub
    have h := A.graph.sub_mem hgu hgv
    have hvsub : (u-v).val = u.val-v.val := rfl
    simpa only [hvsub, ContinuousLinearMap.map_sub, hsub, Pi.sub_apply,
      smul_sub, Prod.mk_sub_mk, du, dv] using h
  exact electronLocalization_center_graph_output_unique L j (u-v).val
    _ _ (electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j (u-v)
      (smoothFiniteFormCore.sub_mem hu hv)) hdiff

private lemma finiteFormMomentumInput_action_sub (j : Fin 3) (u v : Spatial.Bosons.FreeFormDomain) :
    momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j (u-v)) =
      momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j u) -
        momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j v) := by
  let A := momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
  have h : finiteFormMomentumInput j (u-v) =
      finiteFormMomentumInput j u - finiteFormMomentumInput j v := by
    apply Subtype.ext
    rfl
  rw [h]
  exact A.toFun.map_sub _ _

/-- Exact center-L² difference norm on the finite-form core. -/
theorem electronLocalizationFiniteFormCenterDerivative_sub_norm_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u v : Spatial.Bosons.FreeFormDomain)
    (hu : u ∈ smoothFiniteFormCore) (hv : v ∈ smoothFiniteFormCore) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu -
      electronLocalizationFiniteFormCenterDerivative L hL j v hv‖ ^ 2 =
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j u) -
        momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j v)‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
        ‖u.val-v.val‖ ^ 2 := by
  rw [← electronLocalizationFiniteFormCenterDerivative_sub L hL j u v hu hv]
  rw [electronLocalizationFiniteFormCenterDerivative_norm_sq L hL j (u-v)
    (smoothFiniteFormCore.sub_mem hu hv)]
  rw [finiteFormMomentumInput_action_sub]
  rfl


/-- A fixed finite center constant controls the derivative in the actual
free-form norm, giving the Cauchy estimate needed for closure. -/
theorem electronLocalizationFiniteFormCenterDerivative_sub_bound (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u v : Spatial.Bosons.FreeFormDomain)
    (hu : u ∈ smoothFiniteFormCore) (hv : v ∈ smoothFiniteFormCore) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu -
      electronLocalizationFiniteFormCenterDerivative L hL j v hv‖ ≤
      (1 + L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u-v‖ := by
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  let w : Spatial.Bosons.FreeFormDomain := u-v
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun z => sq_nonneg _))
  have hM : ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j (finiteFormMomentumInput j w)‖ ≤ ‖w‖ := by
    have h₁ := (electronLocalization_form_momentum_domination j w).choose_spec
    have h₂ := freeForm_norm_identity w
    have h₂' : ‖freeMomentumModulus
        ⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      dsimp only at h₂
      nlinarith [sq_nonneg ‖w.val‖,
        sq_nonneg ‖freeRootNumber
          ⟨w.val, freeForm_rootNumber_mem (show freeFormOperator.domain from w)⟩‖]
    have hnorm : ‖freeMomentumModulus
        ⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ ≤ ‖w‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂'
    exact h₁.trans hnorm
  have hU : ‖w.val‖ ≤ ‖w‖ := by
    simpa only [freeFormDomainInclusion_apply] using freeFormDomain_embedding w
  have hsq := electronLocalizationFiniteFormCenterDerivative_sub_norm_sq L hL j u v hu hv
  have hK : 0 ≤ 1 + C := by linarith
  have hKsq : 1 + C ≤ (1 + C) ^ 2 := by nlinarith [sq_nonneg C]
  have hboundSq :
      ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu -
        electronLocalizationFiniteFormCenterDerivative L hL j v hv‖ ^ 2 ≤
        ((1+C) * ‖w‖) ^ 2 := by
    have hM' : ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        (finiteFormMomentumInput j u) - momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
        (finiteFormMomentumInput j v)‖ ≤ ‖w‖ := by
      rw [← finiteFormMomentumInput_action_sub]
      exact hM
    have hU' : ‖u.val-v.val‖ ≤ ‖w‖ := by
      have hv : w.val = u.val-v.val := rfl
      rw [hv] at hU
      exact hU
    have hM2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hM'
    have hU2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hU'
    have hC2 := mul_le_mul_of_nonneg_left hU2 hC
    have hK2 := mul_le_mul_of_nonneg_right hKsq (sq_nonneg ‖w‖)
    rw [hsq]
    nlinarith [hM2, hC2, hK2]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    (by simpa only [w, C] using hboundSq)


/-- The finite-form center norm formula is independent of the chosen proof of
coordinate momentum domain membership. -/
theorem electronLocalizationFiniteFormCenterDerivative_norm_sq_any (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore)
    (hj : u.val ∈ (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu‖ ^ 2 =
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j ⟨u.val, hj⟩‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  have h := electronLocalizationFiniteFormCenterDerivative_norm_sq L hL j u hu
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph
      (finiteFormMomentumInput j u))
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph ⟨u.val, hj⟩) rfl
  rw [heq] at h
  exact h


end Spatial.Analysis
