import ExcitationUpperBound.Fock.Density.BoundedDensityWeylGraphAction
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original physical density on the maximal strong number domain. -/
def physicalBoundedDensityOnNumber (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U : Spatial.Bosons.physicalNumberOperator.domain) : Spatial.Bosons.ElectronPhononSpace :=
  amplify volume (boundedDensityMean g hg C hC hb) (Spatial.Bosons.physicalNumberOperator U)

theorem physicalBoundedDensityOnNumber_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U : Spatial.Bosons.physicalNumberOperator.domain) :
    ‖physicalBoundedDensityOnNumber g hg C hC hb U‖ ≤ C * ‖Spatial.Bosons.physicalNumberOperator U‖ := by
  exact ((amplify volume (boundedDensityMean g hg C hC hb)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((amplify_norm_le volume _).trans (boundedDensityMean_opNorm g hg C hC hb)) (norm_nonneg _))

def constantWeylNumberInput (f : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.physicalNumberOperator.domain) :
    Spatial.Bosons.physicalNumberOperator.domain :=
  fiberWeylNumberInput (fun _ => f) stronglyMeasurable_const
    ((eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun _ => le_rfl)) :
      eLpNormEssSup (fun _ : Spatial.EuclideanSpace3 => f) volume ≤ ENNReal.ofReal ‖f‖).trans_lt
        ENNReal.ofReal_lt_top) U

def constantPhysicalFieldKernel (f : Spatial.Bosons.OneBoson) : Spatial.Bosons.BosonKernel ElectronL2 :=
  fiberKernel (fun _ => f) stronglyMeasurable_const.aestronglyMeasurable
    (Eventually.of_forall (fun _ => le_rfl : ∀ x : Spatial.EuclideanSpace3, ‖f‖ ≤ ‖f‖))

/-- Literal strong density Weyl identity on the original full space, without
energy, cutoff or normalization assumptions. -/
theorem physicalBoundedDensityWeyl (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.physicalNumberOperator.domain) :
    (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const).symm
        (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U)) =
      physicalBoundedDensityOnNumber g hg C hC hb U +
        Spatial.Bosons.generalizedField (constantPhysicalFieldKernel (boundedDensityTest g hg C hb f))
          (fiberPhysicalNumberRootInput U) +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • U.val := by
  let V := constantWeylNumberInput f U
  let R := fiberPhysicalNumberRootInput U
  let G := fiberRootRepresentative (fiberPhysicalFromUnshifted R)
  let h := boundedDensityTest g hg C hb f
  have hG := fiberRootRepresentative_original_ae R
  have hF := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => h)
    stronglyMeasurable_const ‖h‖ (Eventually.of_forall (fun _ => le_rfl)) R G hG
  have hGu : (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (G x)) =ᵐ[volume] U.val := by
    filter_upwards [hG] with x hx
    exact hx.trans (congrArg (fun A : Spatial.Bosons.ElectronPhononSpace => A x) (fiberPhysicalNumberRootInput_value U))
  have hW : V.val = fiberWeylUnitary (fun _ => f) stronglyMeasurable_const U.val := rfl
  have hw := fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const U.val
  rw [← hW] at hw
  have he : physicalBoundedDensityOnNumber g hg C hC hb V =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
        (physicalBoundedDensityOnNumber g hg C hC hb U +
          Spatial.Bosons.generalizedField (constantPhysicalFieldKernel h) R + ⟪f, h⟫_ℂ • U.val) := by
    apply Lp.ext
    filter_upwards [physicalNumberOperator_graph_ae U, physicalNumberOperator_graph_ae V,
      amplify_ae volume (boundedDensityMean g hg C hC hb) (Spatial.Bosons.physicalNumberOperator U),
      amplify_ae volume (boundedDensityMean g hg C hC hb) (Spatial.Bosons.physicalNumberOperator V),
      hGu, hF, hw,
      fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const
        (physicalBoundedDensityOnNumber g hg C hC hb U +
          Spatial.Bosons.generalizedField (constantPhysicalFieldKernel h) R + ⟪f, h⟫_ℂ • U.val),
      Lp.coeFn_add (physicalBoundedDensityOnNumber g hg C hC hb U)
        (Spatial.Bosons.generalizedField (constantPhysicalFieldKernel h) R),
      Lp.coeFn_add (physicalBoundedDensityOnNumber g hg C hC hb U +
        Spatial.Bosons.generalizedField (constantPhysicalFieldKernel h) R) (⟪f, h⟫_ℂ • U.val),
      Lp.coeFn_smul ⟪f, h⟫_ℂ U.val] with x hNU hNV hDU hDV hGU hFU hWU hOut hSum hSumS hSmul
    change amplify volume (boundedDensityMean g hg C hC hb) (Spatial.Bosons.physicalNumberOperator V) x = _
    rw [hDV, hOut, hSumS, Pi.add_apply, hSum, Pi.add_apply, hSmul]
    change _ = Spatial.Bosons.weylUnitary f (physicalBoundedDensityOnNumber g hg C hC hb U x +
      Spatial.Bosons.generalizedField (constantPhysicalFieldKernel h) R x + ⟪f, h⟫_ℂ • U.val x)
    change physicalBoundedDensityOnNumber g hg C hC hb U x = _ at hDU
    change Spatial.Bosons.generalizedField (constantPhysicalFieldKernel h) R x = ordinaryFieldHalfMap h (G x) at hFU
    rw [hDU, hFU]
    exact boundedDensityWeyl_graph_action g hg C hC hb f (U.val x) (V.val x)
      (Spatial.Bosons.physicalNumberOperator U x) (Spatial.Bosons.physicalNumberOperator V x) hNU hNV hWU (G x) hGU
  rw [he, LinearIsometryEquiv.symm_apply_apply]

end Spatial.Analysis
