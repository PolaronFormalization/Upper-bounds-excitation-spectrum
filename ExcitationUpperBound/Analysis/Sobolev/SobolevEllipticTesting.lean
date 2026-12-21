import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierWeights

/-! Extending the actual weak elliptic test identity from the compact core to H². -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The actual -Laplacian plus mu, acting on the previously constructed H² test graph. -/
def sobolevEllipticTestOperator (μ : ℝ) : SobolevWeakSpace 2 →L[ℂ] Spatial.OnePhonon :=
  -(∑ j : Fin 3, sobolevCoordinateCLM 2 (SobolevMultiIndex.pureAxis 2 j)) +
    (μ : ℂ) • sobolevCoordinateCLM 2 (SobolevMultiIndex.zero 2)

lemma sobolevEllipticTestOperator_apply (μ : ℝ) (g : SobolevWeakSpace 2) :
    sobolevEllipticTestOperator μ g =
      -(∑ j : Fin 3, g.val (SobolevMultiIndex.pureAxis 2 j)) +
        (μ : ℂ) • g.val (SobolevMultiIndex.zero 2) := by
  simp [sobolevEllipticTestOperator]

lemma sobolevTestDerivative_pureAxis_two (j : Fin 3) (φ : CompactSchwartzTest) :
    sobolevTestDerivative (SobolevMultiIndex.pureAxis 2 j) φ =
      CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.coordinateDerivative j φ) := by
  fin_cases j <;> apply Subtype.ext <;> rfl

/-- The compact test identity, conjugated so its test variable is complex linear. -/
def WeakLaplacianEquation (μ : ℝ) (u f : Spatial.OnePhonon) : Prop :=
  ∀ φ : CompactSchwartzTest,
    ⟪u, sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ)⟫_ℂ =
      ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ

/-- Density in the actual H² graph extends both sides, without assuming u has derivatives. -/
theorem weakLaplacianEquation_iff_sobolevTests (μ : ℝ) (u f : Spatial.OnePhonon) :
    WeakLaplacianEquation μ u f ↔ ∀ g : SobolevWeakSpace 2,
      ⟪u, sobolevEllipticTestOperator μ g⟫_ℂ =
        ⟪f, g.val (SobolevMultiIndex.zero 2)⟫_ℂ := by
  constructor
  · intro hw
    have he := (denseRange_compactTestToSobolev 2).equalizer
      (((innerSL ℂ u).comp (sobolevEllipticTestOperator μ)).continuous)
      (((innerSL ℂ f).comp (sobolevCoordinateCLM 2 (SobolevMultiIndex.zero 2))).continuous)
      (funext fun φ => by
        change ⟪u, sobolevEllipticTestOperator μ (compactTestToSobolev 2 φ)⟫_ℂ =
          ⟪f, (compactTestToSobolev 2 φ).val (SobolevMultiIndex.zero 2)⟫_ℂ
        rw [compactTestToSobolev_zeroth]
        exact hw φ)
    intro g
    exact congrFun he g
  · intro hw φ
    simpa only [compactTestToSobolev_zeroth] using hw (compactTestToSobolev 2 φ)

end Spatial.Analysis
