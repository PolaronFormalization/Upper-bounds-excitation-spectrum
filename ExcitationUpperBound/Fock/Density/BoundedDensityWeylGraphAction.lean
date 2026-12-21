import ExcitationUpperBound.Fock.Density.BoundedDensityWeyl
import StrongCoupling.Spatial.Fock.FiberWeyl
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

/-- Native pointwise graph identity, ready for Bochner amplification without
assuming any slice-domain witness. -/
theorem boundedDensityWeyl_graph_action (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : Spatial.Bosons.OneBoson) (u v Nu Nv : Spatial.Bosons.BosonicFockSpace)
    (hu : (u, Nu) ∈ Spatial.Bosons.numberOperator.graph) (hv : (v, Nv) ∈ Spatial.Bosons.numberOperator.graph)
    (hw : v = Spatial.Bosons.weylUnitary f u) (r : FiberRootDomain)
    (hr : numberDomainEmbedding (1 / 2) (by norm_num) r = u) :
    boundedDensityMean g hg C hC hb Nv = Spatial.Bosons.weylUnitary f
      (boundedDensityMean g hg C hC hb Nu +
        ordinaryFieldHalfMap (boundedDensityTest g hg C hb f) r +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • u) := by
  let U : Spatial.Bosons.numberOperator.domain := ⟨u, numberConjugation_graph_mem hu⟩
  have hNu : Spatial.Bosons.numberOperator U = Nu :=
    Spatial.Bosons.numberOperator.mem_graph_snd_inj (Spatial.Bosons.numberOperator.mem_graph U) hu rfl
  have hNv : Spatial.Bosons.numberOperator (weylNumberInput f U) = Nv :=
    Spatial.Bosons.numberOperator.mem_graph_snd_inj (Spatial.Bosons.numberOperator.mem_graph (weylNumberInput f U)) hv hw.symm
  have hF : ordinaryFieldHalfInput (boundedDensityTest g hg C hb f) r =
      numberConjugationFieldInput (boundedDensityTest g hg C hb f) (numberConjugationGraphInput U) :=
    Subtype.ext hr
  have ht := congrArg (Spatial.Bosons.weylUnitary f) (boundedDensityWeyl g hg C hC hb f U)
  rw [LinearIsometryEquiv.apply_symm_apply] at ht
  change boundedDensityMean g hg C hC hb (Spatial.Bosons.numberOperator (weylNumberInput f U)) = _ at ht
  rw [hNv] at ht
  change _ = Spatial.Bosons.weylUnitary f (boundedDensityMean g hg C hC hb (Spatial.Bosons.numberOperator U) +
    Spatial.Bosons.ordinaryField (boundedDensityTest g hg C hb f)
      (numberConjugationFieldInput (boundedDensityTest g hg C hb f) (numberConjugationGraphInput U)) +
    ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • u) at ht
  rw [hNu, ← hF] at ht
  exact ht

end Spatial.Bosons
