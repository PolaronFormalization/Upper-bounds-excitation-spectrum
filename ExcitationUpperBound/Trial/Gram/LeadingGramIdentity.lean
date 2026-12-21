import ExcitationUpperBound.Trial.Electron.ElectronAutocorrelation
import ExcitationUpperBound.Trial.Projection.FiberProjectionOverlap

/-! Exact Gram identity for the leading physical Pekar trial vectors. -/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace
variable {J : Type*}

theorem pekarElectronProduct_integrable (u : Spatial.Bosons.BosonicFockSpace) :
    Integrable (fun x => pekarCenteredRepresentative x • u) volume := by
  exact pekarCenteredRepresentative_integrable.smul_const u

/-- The actual leading term of the physical fiber trial vector. -/
def pekarLeadingFiberProjection (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) : Spatial.Bosons.BosonicFockSpace :=
  fiberTrialProjection b P (pekarCoherentDisplacement α P)
    (fun x => pekarCenteredRepresentative x • u)

/-- The actual phase-correct field overlap, including the phonon translation. -/
def pekarPhysicalWeylPairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) : ℂ :=
  ⟪u, Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
    fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) v)⟫_ℂ

/-- The leading physical Gram integrand, expressed in relative coordinates. -/
def pekarLeadingGramKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3) : ℂ :=
  pekarElectronAutocorrelation y * pekarPhysicalWeylPairing b α P y u v

private theorem inner_smul_map_smul (A : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (s t : ℂ) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪s • u, A (t • v)⟫_ℂ = ⟪s, t⟫_ℂ * ⟪u, A v⟫_ℂ := by
  rw [A.map_smul, inner_smul_left, inner_smul_right]
  rw [RCLike.inner_apply']
  ring

theorem pekarElectronProduct_relative_overlap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (u v : Spatial.Bosons.BosonicFockSpace) :
    (∫ x, ⟪pekarCenteredRepresentative x • u,
      relativeFiberTranslation b P (pekarCoherentDisplacement α P) y
        (pekarCenteredRepresentative (x + y) • v)⟫_ℂ) =
      pekarLeadingGramKernel b α P u v y := by
  have he (x : Spatial.EuclideanSpace3) :
      ⟪pekarCenteredRepresentative x • u,
        relativeFiberTranslation b P (pekarCoherentDisplacement α P) y
          (pekarCenteredRepresentative (x + y) • v)⟫_ℂ =
      ⟪pekarCenteredRepresentative x, pekarCenteredRepresentative (x + y)⟫_ℂ *
        pekarPhysicalWeylPairing b α P y u v := by
    have hA := congrArg (fun z : Spatial.Bosons.BosonicFockSpace => ⟪u, z⟫_ℂ)
      (relativeFiberTranslation_pekar b α P y v)
    exact (inner_smul_map_smul (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y)
      (pekarCenteredRepresentative x) (pekarCenteredRepresentative (x + y)) u v).trans
        (congrArg (fun z : ℂ => ⟪pekarCenteredRepresentative x,
          pekarCenteredRepresentative (x + y)⟫_ℂ * z) hA)

  calc
    _ = ∫ x, ⟪pekarCenteredRepresentative x, pekarCenteredRepresentative (x + y)⟫_ℂ *
        pekarPhysicalWeylPairing b α P y u v :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := by
      rw [integral_mul_const]
      rfl

theorem pekarLeadingGramKernel_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (u v : Spatial.Bosons.BosonicFockSpace) : Integrable (pekarLeadingGramKernel b α P u v) volume := by
  have h := (relativeFiberOverlap_integrable b P (pekarCoherentDisplacement α P)
    (pekarElectronProduct_integrable u) (pekarElectronProduct_integrable v)).integral_prod_right
  simpa only [pekarElectronProduct_relative_overlap] using h

/-- The leading Gram form is the norm pairing of the original physical
Bochner vectors, not a substituted model form. -/
theorem pekarLeadingFiberProjection_inner
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪pekarLeadingFiberProjection b α P u, pekarLeadingFiberProjection b α P v⟫_ℂ =
      ∫ y, pekarLeadingGramKernel b α P u v y := by
  rw [pekarLeadingFiberProjection, pekarLeadingFiberProjection,
    fiberTrialProjection_inner b P _ (pekarElectronProduct_integrable u)
      (pekarElectronProduct_integrable v)]
  simp_rw [pekarElectronProduct_relative_overlap]

end Spatial
