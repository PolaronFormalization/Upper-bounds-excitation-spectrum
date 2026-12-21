import ExcitationUpperBound.Analysis.Radial.OddSobolevPositivePart
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealOrthogonal

/-! Positive restriction of a real odd H¹ function has a genuine real H¹
zero extension, with every original derivative coordinate masked. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

theorem exists_realOddSobolev_positiveHalfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (d : SobolevRealWeakSpace 1)
    (hodd : sobolevRealOrthogonalIsometry (normalReflection n) d = -d) :
    ∃ p : SobolevRealWeakSpace 1, ∀ β : SobolevMultiIndex 1,
      p.val β = positiveHalfSpaceLp n (d.val β) := by
  have hc : sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex d) = -(SobolevRealWeakSpace.toComplex d) := by
    apply Subtype.ext
    change (sobolevRealOrthogonalIsometry (normalReflection n) d).val = (-d).val
    exact congrArg (fun v : SobolevRealWeakSpace 1 => v.val) hodd
  obtain ⟨p, hp⟩ := exists_oddSobolev_positiveHalfSpace n hn
    (SobolevRealWeakSpace.toComplex d) hc
  have hmem : p.val ∈ sobolevRealWeakGraph 1 := by
    apply (mem_sobolevRealWeakGraph_iff p.val).mpr
    refine ⟨p.property, ?_⟩
    intro β
    change sobolevL2Conjugation (p.val β) = p.val β
    rw [hp β]
    change sobolevL2Conjugation (positiveHalfSpaceLp n (d.val β)) =
      positiveHalfSpaceLp n (d.val β)
    apply Lp.ext
    have hd := sobolevL2Conjugation_ae (d.val β)
    have hfix := ((mem_sobolevRealWeakGraph_iff d.val).mp d.property).2 β
    rw [hfix] at hd
    filter_upwards [sobolevL2Conjugation_ae (positiveHalfSpaceLp n (d.val β)),
      positiveHalfSpaceLp_ae n (d.val β), hd] with x hc hm hd
    rw [hc, hm]
    by_cases hx : x ∈ {y : Spatial.EuclideanSpace3 | 0 < inner ℝ n y}
    · simp only [Set.indicator_of_mem hx]
      exact hd.symm
    · simp only [Set.indicator_of_notMem hx, star_zero]
  exact ⟨⟨p.val, hmem⟩, hp⟩

end Spatial.Analysis
