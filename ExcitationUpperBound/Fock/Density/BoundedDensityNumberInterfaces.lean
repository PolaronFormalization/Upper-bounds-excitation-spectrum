import ExcitationUpperBound.Fock.Density.BoundedDensityWeylGraph
noncomputable section
open MeasureTheory
namespace Spatial.Bosons

theorem numberWeightedStrong_graph (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one) :
    (numberDomainEmbedding 1 zero_le_one u, numberDomainNumber u) ∈ Spatial.Bosons.numberOperator.graph :=
  Spatial.Bosons.numberOperator.mem_graph_iff.mpr ⟨numberDomainNumberInput u,
    (numberDomainEmbedding_apply 1 zero_le_one u).symm, (numberDomainNumber_apply u).symm⟩

theorem weylWeightedMap_ambient (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector σ hσ₀) :
    numberDomainEmbedding σ hσ₀ (weylWeightedMap σ hσ₀ hσ₁ f u) =
      Spatial.Bosons.weylUnitary f (numberDomainEmbedding σ hσ₀ u) :=
  weylWeightedInput_embedding σ hσ₀ hσ₁ f u

theorem boundedDensityStrongMap_on_number (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (u : Spatial.Bosons.numberOperator.domain) :
    boundedDensityStrongMap g hg C hC hb (numberConjugationGraphInput u) =
      boundedDensityOnNumber g hg C hC hb u := by
  have hn : numberDomainNumber (numberConjugationGraphInput u) = Spatial.Bosons.numberOperator u :=
    Spatial.Bosons.numberOperator.mem_graph_snd_inj (numberWeightedStrong_graph (numberConjugationGraphInput u))
      (Spatial.Bosons.numberOperator.mem_graph u) (numberConjugationGraphInput_embedding u)
  change boundedDensityMean g hg C hC hb (numberDomainNumber (numberConjugationGraphInput u)) = _
  exact congrArg (boundedDensityMean g hg C hC hb) hn

theorem boundedDensityStrongMap_on_weylNumber (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.numberOperator.domain) :
    boundedDensityStrongMap g hg C hC hb
      (weylWeightedMap 1 zero_le_one le_rfl f (numberConjugationGraphInput u)) =
        boundedDensityOnNumber g hg C hC hb (weylNumberInput f u) := by
  let z := weylWeightedMap 1 zero_le_one le_rfl f (numberConjugationGraphInput u)
  have he : numberDomainEmbedding 1 zero_le_one z = (weylNumberInput f u).val :=
    (weylWeightedMap_ambient 1 zero_le_one le_rfl f (numberConjugationGraphInput u)).trans
      (congrArg (Spatial.Bosons.weylUnitary f) (numberConjugationGraphInput_embedding u))
  have hn : numberDomainNumber z = Spatial.Bosons.numberOperator (weylNumberInput f u) :=
    Spatial.Bosons.numberOperator.mem_graph_snd_inj (numberWeightedStrong_graph z)
      (Spatial.Bosons.numberOperator.mem_graph (weylNumberInput f u)) he
  change boundedDensityMean g hg C hC hb (numberDomainNumber z) = _
  exact congrArg (boundedDensityMean g hg C hC hb) hn

end Spatial.Bosons
