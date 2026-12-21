import ExcitationUpperBound.Pekar.Orbit.OrbitH1TranslationDerivative

/-! The phase and spatial generators of the chosen minimizer, in its
original H¹ graph, and their parameter derivatives at every orbit point. -/
noncomputable section
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- The original H¹ spatial generators, whose L² values are −∂ⱼψ. -/
def pekarOrbitSpatialGenerator (j : Fin 3) : SobolevWeakSpace 1 :=
  Classical.choose exists_pekarCenteredMinimizer_spatial_generators j

lemma pekarOrbitSpatialGenerator_zeroth (j : Fin 3) :
    (pekarOrbitSpatialGenerator j).val (SobolevMultiIndex.zero 1) =
      -pekarCenteredMinimizer.val (sobolevFirstIndex j) :=
  (Classical.choose_spec exists_pekarCenteredMinimizer_spatial_generators).1 j

/-- Index `none` is the phase direction; `some j` is spatial direction j. -/
def pekarOrbitGenerator : Option (Fin 3) → SobolevWeakSpace 1
  | none => Complex.I • pekarCenteredMinimizer
  | some j => pekarOrbitSpatialGenerator j

theorem pekarOrbitGenerator_phase_hasDerivAt (θ : ℝ) (a : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => pekarOrbitAction (t, a) pekarCenteredMinimizer)
      (pekarOrbitAction (θ, a) (pekarOrbitGenerator none)) θ :=
  pekarOrbitAction_phase_hasDerivAt pekarCenteredMinimizer a θ

theorem pekarOrbitGenerator_spatial_hasDerivAt (j : Fin 3)
    (θ : ℝ) (a : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => pekarOrbitAction
      (θ, a + t • momentumAxis j) pekarCenteredMinimizer)
      (pekarOrbitAction (θ, a) (pekarOrbitGenerator (some j))) 0 := by
  have hd := (Classical.choose_spec
    exists_pekarCenteredMinimizer_spatial_generators).2 j a
  have h := hd.const_smul (Complex.exp ((θ : ℂ) * Complex.I))
  change HasDerivAt (fun t : ℝ => Complex.exp ((θ : ℂ) * Complex.I) •
    sobolevTranslation 1 (a + t • momentumAxis j) pekarCenteredMinimizer)
    (Complex.exp ((θ : ℂ) * Complex.I) •
      sobolevTranslation 1 a (pekarOrbitSpatialGenerator j)) 0
  exact h

/-- These graph-valued derivative fields are continuous on the full
phase/translation parameter space. -/
theorem continuous_pekarOrbitGenerator_orbit (j : Option (Fin 3)) :
    Continuous (fun y : ℝ × Spatial.EuclideanSpace3 =>
      pekarOrbitAction y (pekarOrbitGenerator j)) :=
  continuous_pekarOrbitAction_orbit (pekarOrbitGenerator j)

/-- The phase generator has the exact unit L² norm of the normalized ψ. -/
lemma pekarOrbitGenerator_phase_norm_sq :
    ‖(pekarOrbitGenerator none).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
  change ‖Complex.I • pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1
  rw [norm_smul, Complex.norm_I, one_mul]
  exact pekarCenteredMinimizer_mass

end Spatial.Analysis
