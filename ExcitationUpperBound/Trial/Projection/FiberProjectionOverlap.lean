import ExcitationUpperBound.Trial.Projection.FiberProjection
import ExcitationUpperBound.Trial.Translation.RelativePhase

/-!
# Exact overlap of the physical fiber projections

Both Fubini steps are justified by the product of the two L¹ norms. In
particular, the identity does not require a momentum-domain assumption on
the pointwise Fock vectors and does not replace a physical norm by a model
Gram form.
-/

noncomputable section

namespace Spatial

open MeasureTheory Bosons
open scoped InnerProductSpace ComplexConjugate

variable {J : Type*}

private theorem inner_integral_first
    {F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F)
    (v : Spatial.Bosons.BosonicFockSpace) :
    ⟪∫ x, F x, v⟫_ℂ = ∫ x, ⟪F x, v⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hF, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => inner_conj_symm _ _)

theorem fiberTrialIntegrand_inner_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) (hG : Integrable G) :
    Integrable (fun xz : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ⟪fiberTrialIntegrand b P g F xz.1, fiberTrialIntegrand b P g G xz.2⟫_ℂ)
      (volume.prod volume) := by
  exact (fiberTrialIntegrand_integrable b P g hF).op_fst_snd continuous_inner
    ⟨1, fun u v => by simpa only [one_mul] using norm_inner_le_norm u v⟩
    (fiberTrialIntegrand_integrable b P g hG)

/-- Absolute integrability after changing to a relative translation. -/
theorem relativeFiberOverlap_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) (hG : Integrable G) :
    Integrable (fun xy : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ⟪F xy.1, relativeFiberTranslation b P g xy.2 (G (xy.1 + xy.2))⟫_ℂ)
      (volume.prod volume) := by
  have h := (measurePreserving_prod_add (volume : Measure Spatial.EuclideanSpace3) volume).integrable_comp_of_integrable
    (fiberTrialIntegrand_inner_integrable b P g hF hG)
  simpa only [Function.comp_def, fiberTrialIntegrand_inner] using h

/-- The exact polarized physical overlap. The order of integration is the
relative translation first, as required by Gaussian localization. -/
theorem fiberTrialProjection_inner
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) (hG : Integrable G) :
    ⟪fiberTrialProjection b P g F, fiberTrialProjection b P g G⟫_ℂ =
      ∫ y, ∫ x, ⟪F x, relativeFiberTranslation b P g y (G (x + y))⟫_ℂ := by
  let K : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℂ := fun xz =>
    ⟪fiberTrialIntegrand b P g F xz.1, fiberTrialIntegrand b P g G xz.2⟫_ℂ
  have hK := fiberTrialIntegrand_inner_integrable b P g hF hG
  have hshear := measurePreserving_prod_add (volume : Measure Spatial.EuclideanSpace3) volume
  have hchange := hshear.integral_comp
    (MeasurableEquiv.shearAddRight Spatial.EuclideanSpace3).measurableEmbedding K
  have hKG := relativeFiberOverlap_integrable b P g hF hG
  calc
    ⟪fiberTrialProjection b P g F, fiberTrialProjection b P g G⟫_ℂ =
        ∫ x, ∫ z, K (x, z) := by
      rw [fiberTrialProjection, fiberTrialProjection,
        inner_integral_first (fiberTrialIntegrand_integrable b P g hF)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x =>
        (integral_inner (fiberTrialIntegrand_integrable b P g hG) _).symm)
    _ = ∫ xz, K xz ∂volume.prod volume := (integral_prod K hK).symm
    _ = ∫ xy : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        ⟪F xy.1, relativeFiberTranslation b P g xy.2 (G (xy.1 + xy.2))⟫_ℂ
          ∂volume.prod volume := by
      rw [← hchange]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun xy =>
        fiberTrialIntegrand_inner b P g F G xy.1 xy.2)
    _ = ∫ y, ∫ x, ⟪F x, relativeFiberTranslation b P g y (G (x + y))⟫_ℂ :=
      integral_prod_symm _ hKG

/-- The exact relative kernel specialized to the chosen physical dressing. -/
theorem relativeFiberTranslation_pekar
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.BosonicFockSpace) :
    relativeFiberTranslation b P (pekarCoherentDisplacement α P) y u =
      Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) u) :=
  pekar_relative_weyl_translation b α P y u

/-- Literal Weyl-translation formula for the polarized physical overlap. -/
theorem pekarFiberTrialProjection_inner
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    {F G : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) (hG : Integrable G) :
    ⟪fiberTrialProjection b P (pekarCoherentDisplacement α P) F,
      fiberTrialProjection b P (pekarCoherentDisplacement α P) G⟫_ℂ =
      ∫ y, ∫ x, ⟪F x,
        Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
          fockTranslation b (-y)
            (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) (G (x + y)))⟫_ℂ := by
  rw [fiberTrialProjection_inner b P _ hF hG]
  simp_rw [relativeFiberTranslation_pekar]

end Spatial
