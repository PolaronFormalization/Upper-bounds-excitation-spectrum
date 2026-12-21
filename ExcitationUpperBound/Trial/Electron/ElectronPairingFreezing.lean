import ExcitationUpperBound.Energy.Cross.CrossFieldKernel
import ExcitationUpperBound.Trial.SelectedKernelFreezing

/-! Removal of the physical relative phase and phonon translation after
actual electron L² integration. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {J : Type*}

def pekarPhysicalElectronPairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (U V : Spatial.Bosons.ElectronPhononSpace) : ℂ :=
  ⟪U,(relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).compLpL 2 volume V⟫_ℂ

theorem pekarPhysicalElectronPairing_formula (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (U V : Spatial.Bosons.ElectronPhononSpace) :
    pekarPhysicalElectronPairing b α P y U V=
      Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ))*
        electronUnitaryPairing
          ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b (-y))) U V := by
  have he : relativeFiberTranslation b P (pekarCoherentDisplacement α P) y=
      Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ)) •
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans
          (fockTranslation b (-y))).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    exact relativeFiberTranslation_pekar b α P y
  rw [pekarPhysicalElectronPairing,he,ContinuousLinearMap.smul_compLpL,
    ContinuousLinearMap.smul_apply,inner_smul_right]
  rfl

theorem electronUnitaryPairing_translation_left
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (U V : Spatial.Bosons.ElectronPhononSpace) :
    electronUnitaryPairing ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b (-y))) U V=
      electronUnitaryPairing (Spatial.Bosons.weylUnitary f)
        ((fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U) V := by
  rw [electronUnitaryPairing_integral,electronUnitaryPairing_integral]
  apply integral_congr_ae
  filter_upwards [(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U]
    with x hx
  rw [hx]
  have h := (fockTranslation b y).inner_map_map (U x)
    (fockTranslation b (-y) (Spatial.Bosons.weylUnitary f (V x)))
  rw [fockTranslation_add,add_neg_cancel,fockTranslation_zero] at h
  exact h.symm

theorem electronUnitaryPairing_translation_difference
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson)
    (U V : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronUnitaryPairing ((Spatial.Bosons.weylUnitary f).trans (fockTranslation b (-y))) U V-
      electronUnitaryPairing (Spatial.Bosons.weylUnitary f) U V‖≤
      ‖(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U-U‖*‖V‖ := by
  rw [electronUnitaryPairing_translation_left,electronUnitaryPairing,electronUnitaryPairing,
    ← inner_sub_left]
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : ‖(Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V‖≤1*‖V‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V]
      with x hx
    rw [hx,one_mul]
    exact ((Spatial.Bosons.weylUnitary f).norm_map (V x)).le
  simpa only [one_mul] using h

theorem pekarPhysicalElectronPairing_freezing_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {α c C D p q L B : ℝ}
    (hα : α≠0) (hC : 0≤C) (hD : 0≤D) (hB : 0≤B) (hq : 0≤q) (hq1 : q≤1)
    (P y : Spatial.EuclideanSpace3) (U V : Spatial.Bosons.ElectronPhononSpace)
    (hsmall : ‖(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U-U‖*
      ‖V‖≤C*(Real.sqrt L*‖y‖)^p*B)
    (hkernel : ∀ z : Spatial.EuclideanSpace3,
      ‖electronUnitaryPairing
        ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b z)) U V‖≤
        D*Real.exp (-c*α^2*min (‖y‖^2) 1)*B) :
    ‖pekarPhysicalElectronPairing b α P y U V-
      electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)) U V‖≤
      pekarWeylFreezingBound c C D p q L α P y*B := by
  let E := Real.exp (-c*α^2*min (‖y‖^2) 1)
  let z := electronUnitaryPairing
    ((Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b (-y))) U V
  let w := electronUnitaryPairing (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)) U V
  have hs : ‖z-w‖≤(C*(Real.sqrt L*‖y‖)^p)*B :=
    (electronUnitaryPairing_translation_difference b y _ U V).trans hsmall
  have hw : ‖w‖≤D*E*B := by
    have h := hkernel 0
    have he : (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)).trans (fockTranslation b 0)=
        Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) := by
      apply LinearIsometryEquiv.ext
      intro v
      change fockTranslation b 0 _=_
      rw [fockTranslation_zero]
      rfl
    rw [he] at h
    exact h
  have hl : ‖z-w‖≤(2*D*E)*B :=
    ((norm_sub_le z w).trans (add_le_add (hkernel (-y)) hw)).trans_eq (by ring)
  have hi := le_geometric_interpolation
    (mul_nonneg hC (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) _))
    (show 0≤2*D*E by positivity) hB hq hq1 hs hl
  have hphase : ‖pekarPhysicalElectronPairing b α P y U V-z‖≤
      pekarPhaseCubicConstant*‖P‖*‖y‖^3*D*E*B := by
    rw [pekarPhysicalElectronPairing_formula]
    change ‖Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ))*z-z‖≤_
    rw [← sub_one_mul,norm_mul]
    have hp : ‖Complex.exp (Complex.I*(pekarRelativePhase α P y:ℂ))-1‖≤
        pekarPhaseCubicConstant*‖P‖*‖y‖^3 :=
      Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
        simpa only [Real.norm_eq_abs] using pekarRelativePhase_cubic_bound α hα P y)
    exact (mul_le_mul hp (hkernel (-y)) (norm_nonneg z)
      (by positivity [pekarPhaseCubicConstant_nonneg])).trans_eq (by ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub (pekarPhysicalElectronPairing b α P y U V) z w).trans
    (add_le_add hphase hi)).trans_eq (by dsimp only [pekarWeylFreezingBound,E]; ring)

end Spatial
