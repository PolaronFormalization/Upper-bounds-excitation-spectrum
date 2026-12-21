import ExcitationUpperBound.Fock.Density.BoundedDensityCoherentWeyl
import StrongCoupling.Spatial.Fock.WeylGraphContinuity
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem boundedDensityStrongMap_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (t : Spatial.Bosons.OneBoson) :
    boundedDensityStrongMap g hg C hC hb (coherentExponentialWeighted 1 zero_le_one t) =
      boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) := by
  rw [boundedDensityStrongMap_action]
  apply congrArg (boundedDensityOnNumber g hg C hC hb)
  exact Subtype.ext (coherentExponentialWeighted_ambient 1 zero_le_one t)

theorem boundedDensityStrongMap_weyl_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f t : Spatial.Bosons.OneBoson) :
    boundedDensityStrongMap g hg C hC hb
        (weylWeightedMap 1 zero_le_one le_rfl f (coherentExponentialWeighted 1 zero_le_one t)) =
      boundedDensityOnNumber g hg C hC hb (weylCoherentNumberInput f t) := by
  rw [weylWeightedMap_coherent, map_smul, boundedDensityStrongMap_coherent,
    weylCoherentNumberInput_eq, boundedDensityOnNumber_smul]

/-- The source coherent computation extends by continuity in the ORIGINAL
complete strong number graph. -/
theorem boundedDensityWeyl_graph (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f : Spatial.Bosons.OneBoson)
    (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one) :
    (Spatial.Bosons.weylUnitary f).symm (boundedDensityStrongMap g hg C hC hb
        (weylWeightedMap 1 zero_le_one le_rfl f u)) =
      boundedDensityStrongMap g hg C hC hb u +
        numberDomainField (boundedDensityTest g hg C hb f) u +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • numberDomainEmbedding 1 zero_le_one u := by
  let L := (Spatial.Bosons.weylUnitary f).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedDensityStrongMap g hg C hC hb).comp (weylWeightedMap 1 zero_le_one le_rfl f))
  let R := boundedDensityStrongMap g hg C hC hb +
    numberDomainField (boundedDensityTest g hg C hb f) +
    ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • numberDomainEmbedding 1 zero_le_one
  let K := (L - R).ker
  have hs : Submodule.span ℂ (Set.range (coherentExponentialWeighted 1 zero_le_one)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro v ⟨t, rfl⟩
    change L (coherentExponentialWeighted 1 zero_le_one t) -
      R (coherentExponentialWeighted 1 zero_le_one t) = 0
    apply sub_eq_zero.mpr
    change (Spatial.Bosons.weylUnitary f).symm (boundedDensityStrongMap g hg C hC hb
      (weylWeightedMap 1 zero_le_one le_rfl f (coherentExponentialWeighted 1 zero_le_one t))) = _
    rw [boundedDensityStrongMap_weyl_coherent]
    change _ = boundedDensityStrongMap g hg C hC hb (coherentExponentialWeighted 1 zero_le_one t) +
      numberDomainField (boundedDensityTest g hg C hb f) (coherentExponentialWeighted 1 zero_le_one t) +
      ⟪f, boundedDensityTest g hg C hb f⟫_ℂ •
        numberDomainEmbedding 1 zero_le_one (coherentExponentialWeighted 1 zero_le_one t)
    rw [boundedDensityStrongMap_coherent, numberDomainField_coherent, numberDomainEmbedding_coherent]
    exact boundedDensityOnNumber_weyl_coherent g hg C hC hb f t
  have hd : Dense (K : Set (Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one)) := by
    have htotal := coherentExponentialWeighted_graph_total 1 zero_le_one
      (⊤ : Submodule ℂ Spatial.Bosons.OneBoson) (by simp)
    have he : Set.range (fun t : (⊤ : Submodule ℂ Spatial.Bosons.OneBoson) =>
        coherentExponentialWeighted 1 zero_le_one t) =
        Set.range (coherentExponentialWeighted 1 zero_le_one) := by
      ext v
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨t, Submodule.mem_top⟩, rfl⟩
    rw [he] at htotal
    exact htotal.mono hs
  have hc : IsClosed (K : Set (Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one)) := (L - R).isClosed_ker
  have he : (K : Set (Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one)) = Set.univ :=
    hc.closure_eq.symm.trans hd.closure_eq
  have hu : u ∈ K := by
    change u ∈ (K : Set (Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one))
    rw [he]
    trivial
  exact sub_eq_zero.mp hu

end Spatial.Bosons
