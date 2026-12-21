import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticCoreGraphNorm

/-! Uniqueness of center-indexed derivatives in the actual original
coordinate momentum graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Two L² center derivatives for the same localized input and coordinate
momentum graph agree as actual L² classes. -/
theorem electronLocalization_center_graph_output_unique (L : ℝ) (j : Fin 3)
    (u : Spatial.Bosons.ElectronPhononSpace)
    (a b : Lp Spatial.Bosons.ElectronPhononSpace 2
      (volume : Measure Spatial.EuclideanSpace3))
    (ha : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u, (-Complex.I) • a y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph)
    (hb : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u, (-Complex.I) • b y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) :
    a = b := by
  apply Lp.ext
  filter_upwards [ha, hb] with y hgy hhy
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    hgy hhy rfl
  have h := congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => Complex.I • v) heq
  have hI : (Complex.I : ℂ) * (-Complex.I) = 1 := by
    simp only [mul_neg, Complex.I_mul_I, neg_neg]
  simpa only [smul_smul, hI, one_smul] using h

end Spatial.Analysis
