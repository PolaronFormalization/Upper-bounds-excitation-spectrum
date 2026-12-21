import ExcitationUpperBound.Fock.Density.BoundedDensityNumberInterfaces
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

/-- Exact strong-domain Hilbert-space identity W(f)* dGamma(g) W(f). -/
theorem boundedDensityWeyl (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.numberOperator.domain) :
    (Spatial.Bosons.weylUnitary f).symm (boundedDensityOnNumber g hg C hC hb (weylNumberInput f u)) =
      boundedDensityOnNumber g hg C hC hb u +
        Spatial.Bosons.ordinaryField (boundedDensityTest g hg C hb f)
          (numberConjugationFieldInput (boundedDensityTest g hg C hb f) (numberConjugationGraphInput u)) +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • u.val := by
  have h := boundedDensityWeyl_graph g hg C hC hb f (numberConjugationGraphInput u)
  have hL := boundedDensityStrongMap_on_weylNumber g hg C hC hb f u
  have hD := boundedDensityStrongMap_on_number g hg C hC hb u
  have hF := numberDomainField_apply (boundedDensityTest g hg C hb f) (numberConjugationGraphInput u)
  have hE := numberConjugationGraphInput_embedding u
  calc
    _ = (Spatial.Bosons.weylUnitary f).symm (boundedDensityStrongMap g hg C hC hb
        (weylWeightedMap 1 zero_le_one le_rfl f (numberConjugationGraphInput u))) :=
      congrArg (Spatial.Bosons.weylUnitary f).symm hL.symm
    _ = _ := h
    _ = _ := congrArg₂ (fun (a v : Spatial.Bosons.BosonicFockSpace) => a +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • v)
      (congrArg₂ (fun a b : Spatial.Bosons.BosonicFockSpace => a + b) hD hF) hE

end Spatial.Bosons
