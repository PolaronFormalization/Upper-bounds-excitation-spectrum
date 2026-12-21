import ExcitationUpperBound.Fock.Density.BoundedDensityCoherentAction
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem boundedDensityOnNumber_smul (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (c : ℂ) (u : Spatial.Bosons.numberOperator.domain) :
    boundedDensityOnNumber g hg C hC hb (c • u) =
      c • boundedDensityOnNumber g hg C hC hb u := by
  unfold boundedDensityOnNumber
  have hn : Spatial.Bosons.numberOperator (c • u) = c • Spatial.Bosons.numberOperator u := Spatial.Bosons.numberOperator.toFun.map_smul c u
  rw [hn, map_smul]

theorem boundedDensityOnNumber_weyl_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f t : Spatial.Bosons.OneBoson) :
    (Spatial.Bosons.weylUnitary f).symm
        (boundedDensityOnNumber g hg C hC hb (weylCoherentNumberInput f t)) =
      boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) +
        Spatial.Bosons.ordinaryField (boundedDensityTest g hg C hb f)
          (coherentFieldInput (boundedDensityTest g hg C hb f) t) +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • exponentialVector t := by
  have hD : boundedDensityOnNumber g hg C hC hb (weylCoherentNumberInput f t) =
      Spatial.Bosons.weylCoefficient f t • coherentCreatorOne (t + f) (boundedDensityTest g hg C hb (t + f)) := by
    rw [weylCoherentNumberInput_eq, boundedDensityOnNumber_smul, boundedDensityOnNumber_coherent]
  rw [hD]
  have h := weyl_creation_coherent_conjugation f (boundedDensityTest g hg C hb (t + f)) t
  rw [weylCoherentCreation_action] at h
  rw [h, map_add, coherentCreatorOne_add, inner_add_right,
    boundedDensityTest_pairing g hg C hb f t, add_smul,
    boundedDensityOnNumber_coherent, coherentField_action]
  module

end Spatial.Bosons
