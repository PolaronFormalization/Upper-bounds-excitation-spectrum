import ExcitationUpperBound.Fock.Number.NumberDampedNumber

/-! Strict number damping takes values in the original full number graph.
The construction uses the canonical reciprocal graph isometry; its value
and number action are proved sector by sector. -/
noncomputable section
namespace Spatial.Bosons
open Spatial.HilbertSpace

def numberDampingGraphMap (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] PhononNumberGraph :=
  (Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector 1 zero_le_one).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (numberDamping r (by rw [abs_of_nonneg hr0]; exact hr1.le)+numberDampingNumberMap r hr0 hr1)

theorem numberDampingGraphMap_ambient (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) :
    numberDomainEmbedding 1 zero_le_one (numberDampingGraphMap r hr0 hr1 z)=
      numberDamping r (by rw [abs_of_nonneg hr0]; exact hr1.le) z := by
  rw [numberDomainEmbedding_apply]
  change (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector 1 zero_le_one).domain.subtype
    (Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector 1 zero_le_one
      (numberDamping r _ z+numberDampingNumberMap r hr0 hr1 z))=_
  rw [Spatial.Bosons.numberReciprocalIsometry_ambient]
  apply lp.ext
  funext n
  rw [Spatial.Bosons.numberGraphEmbedding_apply]
  change (((n:ℝ)+1)^(-(1:ℝ)) : ℝ) •
    ((numberDamping r _ z+numberDampingNumberMap r hr0 hr1 z) n)=_
  simp only [lp.coeFn_add,Pi.add_apply,numberDamping_sector,numberDampingNumberMap_sector,
    RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,
    ← add_smul,smul_smul]
  congr 1
  rw [← Complex.ofReal_add,← Complex.ofReal_mul,Real.rpow_neg_one]
  congr 1
  field_simp
  <;> ring

theorem numberDampingGraphMap_number (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) :
    numberDomainNumber (numberDampingGraphMap r hr0 hr1 z)=numberDampingNumberMap r hr0 hr1 z := by
  apply lp.ext
  funext n
  rw [numberDomainNumber_sector,numberDampingGraphMap_ambient,numberDamping_sector,
    numberDampingNumberMap_sector,smul_smul,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem numberDampingGraphMap_norm (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDampingGraphMap r hr0 hr1 z‖≤(1+numberDampingHalfConstant r)*‖z‖ := by
  change ‖Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector 1 zero_le_one
    (numberDamping r _ z+numberDampingNumberMap r hr0 hr1 z)‖≤_
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_add_le _ _).trans ((add_le_add
    (numberDamping_norm_apply_le r _ z) (numberDampingNumberMap_norm r hr0 hr1 z)).trans_eq (by ring))

end Spatial.Bosons
