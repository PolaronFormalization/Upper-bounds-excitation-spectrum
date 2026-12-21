import ExcitationUpperBound.Fock.Number.NumberDampedOperatorPairings
import ExcitationUpperBound.Fock.NumberDampedElectronField
import ExcitationUpperBound.Trial.Electron.ElectronPairingBounds
import ExcitationUpperBound.Fock.Weyl.VacuumFieldWeylPairing

/-! Original translated field sections and their Gaussian matrix-element
bounds on arbitrary actual Bochner number graphs. -/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Bosons
local notation "NG" => Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)
local notation "NU" => numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)

def electronAnnihilationSection (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (U : NG) : Spatial.Bosons.ElectronPhononSpace :=
  transformedTranslatedAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation A y g (NU U)

def electronCreationSection (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (U : NG) : Spatial.Bosons.ElectronPhononSpace :=
  transformedTranslatedCreation unitConfigurationWeight unitConfigurationWeight_measurable
    zero_le_one unitConfigurationWeight_bound unitConfigurationWeight_permutation A y g (NU U)

theorem electronAnnihilationSection_ae (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (U : NG) :
    electronAnnihilationSection A y g U =ᵐ[volume] fun x =>
      ordinaryAnnihilationHalfMap (transformedTranslatedSmearing A y g x) (U x) := by
  have h := configurationWeightedFullAnnihilation_ae unitConfigurationWeight
    unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
    unitConfigurationWeight_permutation (transformedTranslatedSmearing A y g)
    (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
    (transformedTranslatedSmearing_bound A y g) (NU U)
  simpa only [electronAnnihilationSection,transformedTranslatedAnnihilation,
    LinearIsometryEquiv.symm_apply_apply,unitConfigurationAnnihilationHalfMap_eq]
    using h

theorem electronCreationSection_ae (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) (U : NG) :
    electronCreationSection A y g U =ᵐ[volume] fun x =>
      ordinaryCreationHalfMap (transformedTranslatedSmearing A y g x) (U x) := by
  have h := configurationWeightedFullCreation_ae unitConfigurationWeight
    unitConfigurationWeight_measurable zero_le_one unitConfigurationWeight_bound
    unitConfigurationWeight_permutation (transformedTranslatedSmearing A y g)
    (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
    (transformedTranslatedSmearing_bound A y g) (NU U)
  simpa only [electronCreationSection,transformedTranslatedCreation,
    LinearIsometryEquiv.symm_apply_apply,unitConfigurationCreationHalfMap_apply]
    using h

theorem electronCreationSection_annihilation_pairing
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (U V : NG) :
    ⟪electronCreationSection A y g U,(emb).compLpL 2 volume V⟫_ℂ=
      ⟪(emb).compLpL 2 volume U,electronAnnihilationSection A y g V⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [electronCreationSection_ae A y g U,electronAnnihilationSection_ae A y g V,
    (emb).coeFn_compLpL U,(emb).coeFn_compLpL V] with x hc ha hu hv
  rw [hc,ha,hu,hv]
  have h := congrArg star (ordinaryAnnihilationCreationHalf_pairing
    (transformedTranslatedSmearing A y g x) (V x) (U x))
  simpa only [← starRingEnd_apply,inner_conj_symm] using h

theorem electronAnnihilationSection_creation_pairing
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (U V : NG) :
    ⟪electronAnnihilationSection A y g U,(emb).compLpL 2 volume V⟫_ℂ=
      ⟪(emb).compLpL 2 volume U,electronCreationSection A y g V⟫_ℂ := by
  have h := congrArg star (electronCreationSection_annihilation_pairing A y g V U)
  simpa only [← starRingEnd_apply,inner_conj_symm] using h.symm

theorem electronDamped_annihilation_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g f : Spatial.Bosons.OneBoson)
    (t : Spatial.EuclideanSpace3) (U : NG) (X Y : Spatial.Bosons.ElectronPhononSpace)
    (hU : (emb).compLpL 2 volume U=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume X) :
    ‖⟪electronAnnihilationSection A y g U,
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume Y)⟫_ℂ‖≤
      numberDampedFieldConstant r*(‖A‖*‖g‖)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let D := numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)
  let W := ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap
  have he := (emb).coeFn_compLpL U
  rw [hU] at he
  rw [L2.inner_def]
  apply electron_pairing_integral_bound X Y _
    (by positivity [numberDampedFieldConstant_nonneg hr0.le])
  filter_upwards [he,D.coeFn_compLpL X,D.coeFn_compLpL Y,W.coeFn_compLpL (D.compLpL 2 volume Y),
    electronAnnihilationSection_ae A y g U,transformedTranslatedSmearing_bound A y g]
    with x he hX hY hW hA hg
  change D.compLpL 2 volume X x=emb (U x) at he
  rw [hA,hW,hY]
  apply (numberDamped_annihilation_translated_weyl_bound b r hr0 hr1 _ f t
    (U x) (X x) (Y x) (he.symm.trans hX)).trans
  gcongr
  exact numberDampedFieldConstant_nonneg hr0.le

theorem electronDamped_creation_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g f : Spatial.Bosons.OneBoson)
    (t : Spatial.EuclideanSpace3) (U : NG) (X Y : Spatial.Bosons.ElectronPhononSpace)
    (hU : (emb).compLpL 2 volume U=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume X) :
    ‖⟪electronCreationSection A y g U,
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume Y)⟫_ℂ‖≤
      numberDampedFieldConstant r*(‖A‖*‖g‖)*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let D := numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)
  let W := ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap
  have he := (emb).coeFn_compLpL U
  rw [hU] at he
  rw [L2.inner_def]
  apply electron_pairing_integral_bound X Y _
    (by positivity [numberDampedFieldConstant_nonneg hr0.le])
  filter_upwards [he,D.coeFn_compLpL X,D.coeFn_compLpL Y,W.coeFn_compLpL (D.compLpL 2 volume Y),
    electronCreationSection_ae A y g U,transformedTranslatedSmearing_bound A y g]
    with x he hX hY hW hA hg
  change D.compLpL 2 volume X x=emb (U x) at he
  rw [hA,hW,hY]
  apply (numberDamped_creation_translated_weyl_bound b r hr0 hr1 _ f t
    (U x) (X x) (Y x) (he.symm.trans hX)).trans
  gcongr
  exact numberDampedFieldConstant_nonneg hr0.le

theorem electronDamped_number_form_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (f : Spatial.Bosons.OneBoson) (t : Spatial.EuclideanSpace3) (U V : NG) (X Y : Spatial.Bosons.ElectronPhononSpace)
    (hU : (emb).compLpL 2 volume U=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume X)
    (hV : (emb).compLpL 2 volume V=
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume Y)) :
    ‖⟪numberHalfMap.compLpL 2 volume U,numberHalfMap.compLpL 2 volume V⟫_ℂ‖≤
      numberDampingHalfConstant r*Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let D := numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)
  let W := ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap
  have he := (emb).coeFn_compLpL U
  have hv := (emb).coeFn_compLpL V
  rw [hU] at he
  rw [hV] at hv
  rw [L2.inner_def]
  apply electron_pairing_integral_bound X Y _
    (by positivity [numberDampingHalfConstant_nonneg r])
  filter_upwards [he,hv,D.coeFn_compLpL X,D.coeFn_compLpL Y,
    W.coeFn_compLpL (D.compLpL 2 volume Y),numberHalfMap.coeFn_compLpL U,
    numberHalfMap.coeFn_compLpL V] with x he hv hX hY hW hNU hNV
  change D.compLpL 2 volume X x=emb (U x) at he
  change W.compLpL 2 volume (D.compLpL 2 volume Y) x=emb (V x) at hv
  rw [hNU,hNV]
  apply numberDamped_number_form_translated_weyl_bound b r hr0 hr1 f t (U x) (V x) (X x) (Y x)
  · exact he.symm.trans hX
  · exact hv.symm.trans (hW.trans (congrArg W hY))

theorem electronConstantField_pairing (f : Spatial.Bosons.OneBoson) (U V : NG) :
    ⟪(ordinaryFieldHalfMap f).compLpL 2 volume U,(emb).compLpL 2 volume V⟫_ℂ=
      ⟪(emb).compLpL 2 volume U,(ordinaryAnnihilationHalfMap f).compLpL 2 volume V⟫_ℂ+
      ⟪(ordinaryAnnihilationHalfMap f).compLpL 2 volume U,(emb).compLpL 2 volume V⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add
    (L2.integrable_inner (𝕜 := ℂ) ((emb).compLpL 2 volume U)
      ((ordinaryAnnihilationHalfMap f).compLpL 2 volume V))
    (L2.integrable_inner (𝕜 := ℂ) ((ordinaryAnnihilationHalfMap f).compLpL 2 volume U)
      ((emb).compLpL 2 volume V))]
  apply integral_congr_ae
  filter_upwards [(ordinaryFieldHalfMap f).coeFn_compLpL U,(emb).coeFn_compLpL U,
    (emb).coeFn_compLpL V,(ordinaryAnnihilationHalfMap f).coeFn_compLpL U,
    (ordinaryAnnihilationHalfMap f).coeFn_compLpL V] with x hf hu hv ha hb
  rw [hf,hu,hv,ha,hb,ordinaryFieldHalfMap_eq_sum,inner_add_left]
  have h := congrArg star (ordinaryAnnihilationCreationHalf_pairing f (V x) (U x))
  simp only [← starRingEnd_apply,inner_conj_symm] at h
  rw [h]
  ring

theorem electronDamped_constant_field_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (g f : Spatial.Bosons.OneBoson) (t : Spatial.EuclideanSpace3) (U : NG) (X Y : Spatial.Bosons.ElectronPhononSpace)
    (hU : (emb).compLpL 2 volume U=
      (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume X) :
    ‖⟪(ordinaryFieldHalfMap g).compLpL 2 volume U,
      ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)).compLpL 2 volume Y)⟫_ℂ‖≤
      numberDampedFieldConstant r*‖g‖*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖f‖^2))*‖X‖*‖Y‖ := by
  let D := numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith)
  let W := ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b t)).toContinuousLinearEquiv.toContinuousLinearMap
  have he := (emb).coeFn_compLpL U
  rw [hU] at he
  rw [L2.inner_def]
  apply electron_pairing_integral_bound X Y _
    (by positivity [numberDampedFieldConstant_nonneg hr0.le])
  filter_upwards [he,D.coeFn_compLpL X,D.coeFn_compLpL Y,W.coeFn_compLpL (D.compLpL 2 volume Y),
    (ordinaryFieldHalfMap g).coeFn_compLpL U] with x he hX hY hW hg
  change D.compLpL 2 volume X x=emb (U x) at he
  rw [hg,hW,hY]
  let V := numberDampingHalfMap (r*r) (mul_nonneg hr0.le hr0.le) (by nlinarith) (Y x)
  have hv : emb V=D (Y x) := numberDampingHalfMap_ambient _ _ _ _
  rw [← hv]
  exact numberDamped_field_translated_weyl_inner_bound b r hr0 hr1 g f t
    (U x) V (X x) (Y x) (he.symm.trans hX) hv

end Spatial.Analysis
