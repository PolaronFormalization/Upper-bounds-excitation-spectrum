import ExcitationUpperBound.Fock.Weyl.VacuumModeWeylPairing
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Spatial.Fock.MomentumCommutators
import StrongCoupling.Spatial.Fourier.PhononMomentum
import ExcitationUpperBound.Analysis.LpTranslations

/-! Continuous real-linear smearing and translation bounds for the
original ordinary field on its complete number-half domain. -/

noncomputable section

namespace Spatial.Bosons

def ordinaryFieldSmearingMap (u : PhononNumberFormGraph) : Spatial.Bosons.OneBoson →L[ℝ] Spatial.Bosons.BosonicFockSpace :=
  commutatorAnnihilatorCoefficientMap u+(commutatorCreatorCoefficientMap u).restrictScalars ℝ

theorem ordinaryFieldSmearingMap_apply (u : PhononNumberFormGraph) (f : Spatial.Bosons.OneBoson) :
    ordinaryFieldSmearingMap u f=ordinaryFieldHalfMap f u := by
  change fiberOrdinaryAnnihilator f u+fiberOrdinaryCreator f u=ordinaryFieldHalfMap f u
  exact fiberOrdinaryField_eq f u

theorem ordinaryFieldSmearingMap_norm (u : PhononNumberFormGraph) (f : Spatial.Bosons.OneBoson) :
    ‖ordinaryFieldSmearingMap u f‖≤2*‖f‖*‖u‖ := by
  rw [ordinaryFieldSmearingMap_apply]
  exact ordinaryFieldHalfLinear_norm f u

theorem ordinaryFieldHalfMap_sub_smearing (f g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (f-g) u=ordinaryFieldHalfMap f u-ordinaryFieldHalfMap g u := by
  simpa only [ordinaryFieldSmearingMap_apply] using (ordinaryFieldSmearingMap u).map_sub f g

theorem ordinaryFieldHalfMap_real_smul (c : ℝ) (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (c • f) u=c • ordinaryFieldHalfMap f u := by
  simpa only [ordinaryFieldSmearingMap_apply] using (ordinaryFieldSmearingMap u).map_smul c f

theorem ordinaryFieldHalfMap_translation_difference {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    fockTranslation b y (ordinaryFieldHalfMap f u)-ordinaryFieldHalfMap f u =
      ordinaryFieldHalfMap (oneBosonTranslation y f)
        (secondQuantizationNumberGraph b (oneBosonTranslation y) u-u) +
      ordinaryFieldHalfMap (oneBosonTranslation y f-f) u := by
  change secondQuantization b (oneBosonTranslation y) (ordinaryFieldHalfMap f u)-_=_
  rw [secondQuantization_field, map_sub, ordinaryFieldHalfMap_sub_smearing]
  abel

/-- The field translation loss is controlled by its actual smearing and
the original half-number translation orbit, with no weighted momentum assumption. -/
theorem ordinaryFieldHalfMap_translation_norm {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    ‖fockTranslation b y (ordinaryFieldHalfMap f u)-ordinaryFieldHalfMap f u‖ ≤
      2*‖f‖*‖secondQuantizationNumberGraph b (oneBosonTranslation y) u-u‖ +
      2*‖oneBosonTranslation y f-f‖*‖u‖ := by
  rw [ordinaryFieldHalfMap_translation_difference]
  exact (norm_add_le _ _).trans (add_le_add
    (by
      have h := ordinaryFieldHalfLinear_norm (oneBosonTranslation y f)
        (secondQuantizationNumberGraph b (oneBosonTranslation y) u-u)
      change ‖ordinaryFieldHalfMap (oneBosonTranslation y f)
        (secondQuantizationNumberGraph b (oneBosonTranslation y) u-u)‖≤_ at h
      simpa only [LinearIsometryEquiv.norm_map] using h)
    (ordinaryFieldHalfLinear_norm _ _))

end Spatial.Bosons
