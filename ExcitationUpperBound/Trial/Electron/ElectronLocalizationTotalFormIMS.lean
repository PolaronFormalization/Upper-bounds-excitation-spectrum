import ExcitationUpperBound.Trial.Electron.ElectronLocalizationSingularInteractionIntegral
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFreeFormIntegral
import StrongCoupling.Spatial.Interaction.GrossTransform.FormRepresentation

/-! Exact averaged IMS identity for the complete original singular Hamiltonian
quadratic form, with the spatial localization error. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The exact profile-gradient contribution to the kinetic IMS formula. -/
def electronLocalizationIMSError (L : ℝ) (u : Spatial.Bosons.FreeFormDomain) : ℝ :=
  (L⁻¹ ^ 2 * ∑ j : Fin 3,
    ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2

/-- The averaged original free-form graph norm has exactly the spatial
kinetic localization error. -/
theorem electronLocalization_form_norm_sq_source (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    (∫ y : Spatial.EuclideanSpace3,
      ‖electronLocalizationFormAt L y u‖ ^ 2 ∂volume) =
      ‖u‖ ^ 2 + electronLocalizationIMSError L u := by
  have hfree := (electronLocalization_free_quadratic_integral L hL u).2
  have hnorm := uniformFreeEnergy_norm u
  change (∫ y : Spatial.EuclideanSpace3,
      electronLocalizationFreeQuadratic L y u ∂volume) =
      ‖u.val‖ ^ 2 +
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
        ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖ ^ 2 +
        electronLocalizationIMSError L u at hfree
  rw [(electronLocalization_form_norm_sq_integral L hL u).2, hfree]
  rw [uniformFreeEnergy, freeFormDomainInclusion_apply] at hnorm
  linarith

/-- The base kinetic plus number form is center-integrable and has precisely
the spatial IMS error. -/
theorem electronLocalization_baseForm_integral (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (uniformBaseForm (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      (uniformBaseForm (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re ∂volume) =
      (uniformBaseForm u u).re + electronLocalizationIMSError L u := by
  let U : Spatial.EuclideanSpace3 → Spatial.Bosons.FreeFormDomain :=
    fun y => electronLocalizationFormAt L y u
  have hform := electronLocalization_form_norm_sq_integral L hL u
  have hmass := electronLocalization_mass_resolution L hL u.val
  have hmassAt : Integrable (fun y : Spatial.EuclideanSpace3 => ‖(U y).val‖ ^ 2) volume := by
    apply hmass.1.congr
    exact (electronLocalizationFormAt_ae L hL u).mono
      (fun y hy => congrArg (fun w : Spatial.Bosons.ElectronPhononSpace => ‖w‖ ^ 2) hy.symm)
  have hbase (y : Spatial.EuclideanSpace3) :
      (uniformBaseForm (U y) (U y)).re =
        ‖U y‖ ^ 2 - ‖(U y).val‖ ^ 2 := by
    have hn := uniformBaseForm_norm (U y)
    rw [freeFormDomainInclusion_apply] at hn
    linarith
  have hbaseI : Integrable
      (fun y : Spatial.EuclideanSpace3 => (uniformBaseForm (U y) (U y)).re)
      volume := (hform.1.sub hmassAt).congr
        (Eventually.of_forall (fun y => (hbase y).symm))
  constructor
  · exact hbaseI
  · have hmassAtEq :
        (∫ y : Spatial.EuclideanSpace3, ‖(U y).val‖ ^ 2 ∂volume) =
          ‖u.val‖ ^ 2 := by
      calc
        _ = ∫ y : Spatial.EuclideanSpace3,
            ‖electronLocalization L y u.val‖ ^ 2 ∂volume := by
          apply integral_congr_ae
          exact (electronLocalizationFormAt_ae L hL u).mono
            (fun y hy => congrArg (fun w : Spatial.Bosons.ElectronPhononSpace => ‖w‖ ^ 2) hy)
        _ = _ := hmass.2
    calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          (‖U y‖ ^ 2 - ‖(U y).val‖ ^ 2) ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall hbase
      _ = (∫ y : Spatial.EuclideanSpace3, ‖U y‖ ^ 2 ∂volume) -
          (∫ y : Spatial.EuclideanSpace3, ‖(U y).val‖ ^ 2 ∂volume) :=
        integral_sub hform.1 hmassAt
      _ = (uniformBaseForm u u).re + electronLocalizationIMSError L u := by
        rw [electronLocalization_form_norm_sq_source L hL u, hmassAtEq]
        have hn := uniformBaseForm_norm u
        rw [freeFormDomainInclusion_apply] at hn
        linarith

/-- The complete singular quadratic form on the original electron-phonon
carrier satisfies the exact center-integrated IMS identity. -/
theorem electronLocalization_totalLimitForm_integral
    (L : ℝ) (hL : 0 < L) (α : ℝ) (hα : 0 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (constructionTotalLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      (constructionTotalLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re ∂volume) =
      (constructionTotalLimitForm α hα u u).re +
        electronLocalizationIMSError L u := by
  have hb := electronLocalization_baseForm_integral L hL u
  have hi := electronLocalization_singularInteraction_integrable L hL α hα u
  have hpoint (y : Spatial.EuclideanSpace3) :
      (constructionTotalLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re =
      (uniformBaseForm (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re +
      (constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re := by
    rw [constructionTotalLimitForm_apply, Complex.add_re]
  constructor
  · exact (hb.1.add hi.re).congr
      (Eventually.of_forall (fun y => (hpoint y).symm))
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          (uniformBaseForm (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re +
          (constructionLimitForm α hα (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall hpoint
      _ = (∫ y : Spatial.EuclideanSpace3,
          (uniformBaseForm (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume) +
          (∫ y : Spatial.EuclideanSpace3,
          (constructionLimitForm α hα (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume) :=
        integral_add hb.1 hi.re
      _ = _ := by
        have hRe := integral_re hi
        change (∫ y : Spatial.EuclideanSpace3,
          (constructionLimitForm α hα (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume) =
          (∫ y : Spatial.EuclideanSpace3,
            constructionLimitForm α hα (electronLocalizationFormAt L y u)
              (electronLocalizationFormAt L y u) ∂volume).re at hRe
        rw [hb.2, hRe,
          electronLocalization_singularInteraction_integral L hL α hα u,
          constructionTotalLimitForm_apply, Complex.add_re]
        ring

end Spatial.Analysis
