import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFiniteCore

/-! The accepted finite-form core inherits the exact original-space compact
kinetic IMS and each localized momentum graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- A finite-form core vector has one literal compact C¹ Fock representative. -/
theorem electronLocalization_finiteFormCore_representative
    (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∃ f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace,
      ∃ hf : ContDiff ℝ 1 f, ∃ hs : HasCompactSupport f,
        u.val = compactFunctionL2 f hf.continuous hs := by
  have hcore : Spatial.Bosons.freeFormDomainInclusion u ∈ smoothFiniteProductCore := hu
  obtain ⟨f, hf, hs, he⟩ := electronLocalization_finiteProductCore_representative _ hcore
  exact ⟨f, hf, hs, (freeFormDomainInclusion_apply u).symm.trans he⟩

/-- For every center, localization of a finite-form core vector is in the
actual coordinate momentum graph. -/
theorem electronLocalization_finiteFormCore_momentum_graph (L : ℝ)
    (y : Spatial.EuclideanSpace3) (j : Fin 3)
    (u : Spatial.Bosons.FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∃ d : Spatial.Bosons.ElectronPhononSpace,
      (electronLocalization L y u.val, (-Complex.I) • d) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  obtain ⟨f, hf, hs, he⟩ := electronLocalization_finiteFormCore_representative u hu
  rw [he]
  obtain ⟨d, _, hg⟩ := electronLocalization_compactCore_momentum_graph L y hf hs j
  exact ⟨d, hg⟩

end Spatial.Analysis
