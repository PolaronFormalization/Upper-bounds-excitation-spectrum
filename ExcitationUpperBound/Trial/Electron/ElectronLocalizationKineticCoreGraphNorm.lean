import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticCoreL2

/-! Exact graph-output norm for the compact center-L² derivative, with
operator outputs identified by uniqueness in the original momentum graph. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The center-L² derivative has the same fiber norm as the literal compact
localized derivative at almost every center. -/
theorem electronLocalizationCoreCenterDerivative_norm_ae (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖electronLocalizationCoreCenterDerivative L hL j hf hs y‖ =
      ‖compactFunctionL2 (smoothTestAxisDerivative (electronLocalizationCoreValue L y f) j)
        (smoothTestAxisDerivative_continuous _ j (electronLocalizationCoreValue_contDiff L y hf))
        (strongPartial_hasCompactSupport
          (electronLocalizationCoreValue_hasCompactSupport L y hs)
          (smoothTest_hasStrongPartial _ j (electronLocalizationCoreValue_contDiff L y hf)))‖ := by
  filter_upwards [electronLocalizationCoreCenterDerivative_graph_ae L hL j hf hs] with y hcenter
  let g := electronLocalizationCoreValue L y f
  have hg : ContDiff ℝ 1 g := electronLocalizationCoreValue_contDiff L y hf
  have hgs : HasCompactSupport g := electronLocalizationCoreValue_hasCompactSupport L y hs
  let D := compactFunctionL2 (smoothTestAxisDerivative g j)
    (smoothTestAxisDerivative_continuous g j hg)
    (strongPartial_hasCompactSupport hgs (smoothTest_hasStrongPartial g j hg))
  have hgraphD : (electronLocalization L y (compactFunctionL2 f hf.continuous hs),
      (-Complex.I) • D) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
    rw [electronLocalization_compactCore_eq L y hf hs]
    exact Spatial.Bosons.weylDerivative_compact_momentum_graph hg.continuous hgs
      (smoothTest_hasStrongPartial g j hg) (smoothTestAxisDerivative_continuous g j hg)
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    hcenter hgraphD rfl
  have hnorm := congrArg norm heq
  simpa only [D, g, norm_smul, norm_neg, Complex.norm_I, one_mul] using hnorm

/-- The center-L² kinetic identity expressed with the actual original
coordinate momentum action on the compact Fock-valued input. -/
theorem electronLocalizationCoreCenterDerivative_momentum_norm_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∃ hj : compactFunctionL2 f hf.continuous hs ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain,
      ‖electronLocalizationCoreCenterDerivative L hL j hf hs‖ ^ 2 =
        ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
          ⟨compactFunctionL2 f hf.continuous hs, hj⟩‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
          ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 := by
  let D := compactFunctionL2 (smoothTestAxisDerivative f j)
    (smoothTestAxisDerivative_continuous f j hf)
    (strongPartial_hasCompactSupport hs (smoothTest_hasStrongPartial f j hf))
  have hg : (compactFunctionL2 f hf.continuous hs, (-Complex.I) • D) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph :=
    Spatial.Bosons.weylDerivative_compact_momentum_graph hf.continuous hs
      (smoothTest_hasStrongPartial f j hf) (smoothTestAxisDerivative_continuous f j hf)
  have hm := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_domain_of_mem_graph hg
  refine ⟨hm, ?_⟩
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph
      ⟨compactFunctionL2 f hf.continuous hs, hm⟩) hg rfl
  have hnorm : ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
      ⟨compactFunctionL2 f hf.continuous hs, hm⟩‖ = ‖D‖ := by
    have h := congrArg norm heq
    simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using h
  rw [hnorm]
  rw [l2_norm_sq (𝕜 := ℂ)]
  have hnormAE := electronLocalizationCoreCenterDerivative_norm_ae L hL j hf hs
  rw [integral_congr_ae (hnormAE.mono (fun y hy => congrArg (fun t : ℝ => t ^ 2) hy))]
  exact electronLocalization_compactCore_kinetic_IMS L hL j hf hs

end Spatial.Analysis
