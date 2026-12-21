import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import ExcitationUpperBound.Fiber.FullSpaceSingularLocalization
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationTotalFormIMS

/-! Physical full-form IMS ingredients on the original ambient-norm domain.
The free graph norm is used only as an algebraic energy coordinate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- The exact free kinetic plus alpha-weighted original number energy,
expressed using the already verified original graph identity. -/
theorem alphaFullGraphAction_norm_sq (α : ℝ) (hα : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain) :
    ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
      (alphaFullFormGraphMap α (by linarith) u)‖^2 =
      ‖u‖^2 - ‖u.val‖^2 + (α⁻¹^2-1)*‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  have ha := alphaFullFormGraphInput_norm_sq α (by linarith) u
  have hg := graphDomain_norm_sq (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    (alphaFullFormGraphMap α (by linarith) u)
  rw [alphaFullFormGraphMap_inclusion,freeFormDomainInclusion_apply] at hg
  have hf := freeForm_norm_identity u
  rw [uniformRootInput_action]
  change ‖alphaFullFormGraphMap α (by linarith) u‖^2 = _ at ha
  nlinarith only [ha,hg,hf]

/-- This is the actual negative-c_v Hamiltonian, including the exact singular
annihilation limit; the ambient norm of its physical domain is unchanged. -/
theorem fullSpacePhysicalForm_diagonal_graph (α : ℝ) (hα : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain) :
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re =
      ‖u‖^2 - ‖u.val‖^2 + (α⁻¹^2-1)*‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)‖^2 -
        2*(weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
          unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα (dilationAmplitude (2*Real.pi))
          (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re := by
  have h := weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
    (dilationAmplitude (2*Real.pi)) (alphaFullFormGraphMap α (by linarith) u)
  rw [alphaFullGraphAction_norm_sq α hα u] at h
  exact h

/-- Exact averaged kinetic plus alpha-scaled number energy on the physical
states, obtained from the original graph, mass and number identities. -/
theorem electronLocalization_alphaFullGraphAction_integral
    (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (u : Spatial.Bosons.FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖K (T (electronLocalizationFormAt L y u))‖^2) volume ∧
    (∫ y : Spatial.EuclideanSpace3, ‖K (T (electronLocalizationFormAt L y u))‖^2 ∂volume) =
      ‖K (T u)‖^2 + electronLocalizationIMSError L u := by
  let U := fun y : Spatial.EuclideanSpace3 => electronLocalizationFormAt L y u
  have hm := electronLocalization_mass_resolution L hL u.val
  have hma : (fun y : Spatial.EuclideanSpace3 => ‖(U y).val‖^2) =ᵐ[volume]
      fun y => ‖electronLocalization L y u.val‖^2 :=
    (electronLocalizationFormAt_ae L hL u).mono
      (fun y hy => congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => ‖v‖^2) hy)
  have hmi := hm.1.congr hma.symm
  have hme := (integral_congr_ae hma).trans hm.2
  have hn := electronLocalization_form_rootNumber_integral L hL u (uniformRootInput u).property
  have hinput : (⟨u.val,(uniformRootInput u).property⟩ :
      (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) = uniformRootInput u := Subtype.ext rfl
  rw [hinput] at hn
  have hna : (fun y : Spatial.EuclideanSpace3 =>
      ‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput (U y))‖^2) =ᵐ[volume]
      fun y => ‖Spatial.Bosons.physicalNumberPower (1/2)
        ⟨electronLocalization L y u.val,electronLocalization_form_rootNumber_domain L y u⟩‖^2 := by
    filter_upwards [electronLocalizationFormAt_ae L hL u] with y hy
    have he : uniformRootInput (U y) =
        ⟨electronLocalization L y u.val,electronLocalization_form_rootNumber_domain L y u⟩ :=
      Subtype.ext hy
    rw [he]
  have hni := hn.1.congr hna.symm
  have hne := (integral_congr_ae hna).trans hn.2
  have hgi : Integrable (fun y => ‖U y‖^2) volume :=
    (electronLocalization_form_norm_sq_integral L hL u).1
  have hge : (∫ y, ‖U y‖^2 ∂volume) = ‖u‖^2 + electronLocalizationIMSError L u :=
    electronLocalization_form_norm_sq_source L hL u
  have hi := (hgi.sub hmi).add (hni.const_mul (α⁻¹^2-1))
  constructor
  · exact hi.congr (Eventually.of_forall fun y =>
      (alphaFullGraphAction_norm_sq α hα (U y)).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          (‖U y‖^2-‖(U y).val‖^2) +
            (α⁻¹^2-1)*‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput (U y))‖^2 ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y => alphaFullGraphAction_norm_sq α hα (U y))
      _ = _ := by
        have hadd := integral_add (hgi.sub hmi) (hni.const_mul (α⁻¹^2-1))
        have hsub := integral_sub hgi hmi
        simp only [Pi.sub_apply] at hadd hsub
        rw [hadd, hsub, integral_const_mul, hge, hme, hne,
          alphaFullGraphAction_norm_sq α hα u]
        ring

/-- Blueprint electron-localization identity for the actual physical singular
Hamiltonian: every term is center-integrable and only the kinetic IMS error
survives. The error contains the physical ambient norm squared. -/
theorem electronLocalization_fullSpacePhysicalForm_integral
    (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)).re) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)).re ∂volume) =
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re + electronLocalizationIMSError L u := by
  let T := alphaFullFormGraphMap α (by linarith)
  let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
  let U := fun y : Spatial.EuclideanSpace3 => electronLocalizationFormAt L y u
  let s : Spatial.Bosons.FreeFormDomain → ℂ := fun v =>
    weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
      (dilationAmplitude (2*Real.pi)) (T v) (T v)
  have hp (v : Spatial.Bosons.FreeFormDomain) :
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v)
        (show freeFormOperator.domain from v)).re = ‖K (T v)‖^2 - 2*(s v).re :=
    weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
      (dilationAmplitude (2*Real.pi)) (T v)
  have hk := electronLocalization_alphaFullGraphAction_integral α hα L hL u
  have hs := electronLocalization_singularAnnihilation_integral α hα
    (dilationAmplitude (2*Real.pi)) L hL u
  have hsr : Integrable (fun y : Spatial.EuclideanSpace3 => (s (U y)).re) volume := hs.1.re
  have hse : (∫ y : Spatial.EuclideanSpace3, (s (U y)).re ∂volume) = (s u).re :=
    (integral_re hs.1).trans (congrArg Complex.re hs.2)
  have hi := hk.1.sub (hsr.const_mul 2)
  constructor
  · exact hi.congr (Eventually.of_forall fun y => (hp (U y)).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3, ‖K (T (U y))‖^2 - 2*(s (U y)).re ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y => hp (U y))
      _ = _ := by
        have hsub := integral_sub hk.1 (hsr.const_mul 2)
        rw [hsub,integral_const_mul,hk.2,hse,hp u]
        ring

end Spatial.Analysis
