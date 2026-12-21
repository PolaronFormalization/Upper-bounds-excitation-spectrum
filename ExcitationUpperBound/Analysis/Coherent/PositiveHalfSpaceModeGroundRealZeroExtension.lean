import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundFullFormContinuity
import ExcitationUpperBound.Analysis.HalfSpaceZeroExtension
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealApproximation

/-! Fixed-real elements of the existing H¹₀ half-space graph have a genuine
real full-space zero extension in every original weak coordinate. -/
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

theorem halfSpaceRealZeroBoundary_coordinate_ae
    (n : Spatial.EuclideanSpace3) (v : HalfSpaceRealZeroBoundarySpace n)
    (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n)), (v.val.val β x).im = 0 := by
  have hv := congrArg (fun w : HalfSpaceSobolevAmbient n => w β) v.property
  have hp := halfSpaceRealProjection_coordinate_ae n v.val.val β
  rw [hv] at hp
  filter_upwards [hp] with x hx
  have hi := congrArg Complex.im hx
  simpa only [Complex.ofReal_im] using hi

theorem exists_halfSpaceRealZeroExtension
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    ∃ u : SobolevRealWeakSpace 1,
      (∀ β : SobolevMultiIndex 1,
        u.val β =ᵐ[volume]
          (positiveNormalHalfSpace n).indicator (v.val.val β)) ∧
      halfSpaceSobolevRestriction n (SobolevRealWeakSpace.toComplex u) =
        v.val.val := by
  obtain ⟨u, hu, hres⟩ := exists_halfSpaceZeroExtension n hn v.val
  have hreal (β : SobolevMultiIndex 1) :
      ∀ᵐ x ∂volume, (u.val β x).im = 0 := by
    have hinside := (ae_restrict_iff'
      (isOpen_affinePositiveHalfSpace n 0).measurableSet).mp
        (halfSpaceRealZeroBoundary_coordinate_ae n v β)
    filter_upwards [hu β, hinside] with x hx hi
    rw [hx]
    by_cases hmem : x ∈ positiveNormalHalfSpace n
    · rw [indicator_of_mem hmem]
      exact hi hmem
    · rw [indicator_of_notMem hmem]
      exact Complex.zero_im
  have hgraph : u.val ∈ sobolevRealWeakGraph 1 := by
    apply (mem_sobolevRealWeakGraph_iff u.val).mpr
    refine ⟨u.property, ?_⟩
    intro β
    apply Lp.ext
    filter_upwards [sobolevL2Conjugation_ae (u.val β), hreal β] with x hx hi
    rw [hx]
    apply Complex.ext <;> simp only [Complex.star_def,
      Complex.conj_re, Complex.conj_im, hi, neg_zero]
  let ur : SobolevRealWeakSpace 1 := ⟨u.val, hgraph⟩
  refine ⟨ur, ?_, ?_⟩
  · exact hu
  · exact hres

end Spatial.Analysis
