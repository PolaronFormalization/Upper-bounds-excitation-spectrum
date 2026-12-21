import ExcitationUpperBound.Pekar.LinearizedWeakScaling

/-! Physical real H¹ translation kernel. The modes are transported through
the actual normalization bijection, with literal derivative representatives. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis

private lemma normalization_dilation_add (h k : SobolevWeakSpace 1) :
    sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos (h+k) =
      sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos h +
      sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos k := by
  apply sobolevWeakSpace_zeroth_injective 1
  simp only [sobolevDilation_zeroth]
  have hc (u v : SobolevWeakSpace 1) : (u+v).val (SobolevMultiIndex.zero 1) =
      u.val (SobolevMultiIndex.zero 1) + v.val (SobolevMultiIndex.zero 1) :=
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_add u v
  rw [hc, hc, sobolevDilation_zeroth, sobolevDilation_zeroth, map_add]

private lemma normalization_real_dilation_add (h k : SobolevRealWeakSpace 1) :
    sobolevRealDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos (h+k) =
      sobolevRealDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos h +
      sobolevRealDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos k := by
  apply Subtype.ext
  change (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos
    (SobolevRealWeakSpace.toComplex h + SobolevRealWeakSpace.toComplex k)).val =
    (sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos
      (SobolevRealWeakSpace.toComplex h) +
      sobolevDilation pekarUnitChoquardScale pekarUnitChoquardScale_pos
      (SobolevRealWeakSpace.toComplex k)).val
  exact congrArg (fun u : SobolevWeakSpace 1 => u.val) (normalization_dilation_add _ _)

/-- The normalization on tests is real linear on the existing graphs. -/
def pekarUnitLinearizedTransportLinear : SobolevRealWeakSpace 1 →ₗ[ℝ] SobolevRealWeakSpace 1 where
  toFun := pekarUnitLinearizedTransport
  map_add' h k := by
    unfold pekarUnitLinearizedTransport
    rw [normalization_real_dilation_add, smul_add]
  map_smul' c h := by
    change pekarUnitLinearizedTransport (c • h) = c • pekarUnitLinearizedTransport h
    unfold pekarUnitLinearizedTransport
    rw [sobolevRealDilation_smul]
    exact smul_comm _ _ _

/-- A physical derivative mode, obtained from an actual normalized H¹
mode by the verified inverse scaling. Its literal derivative is proved below. -/
def pekarCenteredRealDerivativeMode (j : Fin 3) : SobolevRealWeakSpace 1 :=
  pekarUnitChoquardScale • pekarUnitLinearizedTransportInverse
    (positiveHalfSpaceGround_realDerivativeMode (momentumAxis j) (momentumAxis_norm j))

lemma pekarCenteredRealDerivativeMode_transport (j : Fin 3) :
    pekarUnitLinearizedTransportLinear (pekarCenteredRealDerivativeMode j) =
      pekarUnitChoquardScale •
        positiveHalfSpaceGround_realDerivativeMode (momentumAxis j) (momentumAxis_norm j) := by
  unfold pekarCenteredRealDerivativeMode
  rw [map_smul]
  exact congrArg (fun v : SobolevRealWeakSpace 1 => pekarUnitChoquardScale • v)
    (pekarUnitLinearizedTransport_right_inverse _)

private lemma normalized_profile_direction (x n : Spatial.EuclideanSpace3) :
    fderiv ℝ pekarUnitChoquardRepresentative x n =
      (pekarUnitChoquardAmplitude : ℂ) * (pekarUnitChoquardScale⁻¹ : ℝ) *
        fderiv ℝ pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x) n := by
  let L : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
    pekarUnitChoquardScale⁻¹ • ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3
  have hd := (((pekarCenteredRepresentative_contDiff.differentiable (by simp) _).hasFDerivAt).comp
    x L.hasFDerivAt).const_smul (pekarUnitChoquardAmplitude : ℂ)
  have he := congrArg (fun F : Spatial.EuclideanSpace3 →L[ℝ] ℂ => F n) hd.fderiv
  change fderiv ℝ pekarUnitChoquardRepresentative x n =
    (pekarUnitChoquardAmplitude : ℂ) •
      (fderiv ℝ pekarCenteredRepresentative (pekarUnitChoquardScale⁻¹ • x)
        (pekarUnitChoquardScale⁻¹ • n)) at he
  rw [map_smul] at he
  simpa only [Complex.real_smul, smul_eq_mul, mul_assoc] using he

/-- The physical modes' actual L² representatives are ∂ⱼψ, with no
unidentified scalar or assumed derivative vector. -/
theorem pekarCenteredRealDerivativeMode_zeroth_ae (j : Fin 3) :
    (SobolevRealWeakSpace.toComplex (pekarCenteredRealDerivativeMode j)).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => fderiv ℝ pekarCenteredRepresentative x (momentumAxis j)) := by
  let a := pekarUnitChoquardScale
  let b := pekarUnitChoquardAmplitude
  let m := positiveHalfSpaceGround_realDerivativeMode (momentumAxis j) (momentumAxis_norm j)
  let v := pekarUnitLinearizedTransportInverse m
  have ht := pekarUnitLinearizedTransport_zeroth_ae v
  rw [pekarUnitLinearizedTransport_right_inverse m] at ht
  have hm := positiveHalfSpaceGround_realDerivativeMode_zeroth_ae
    (momentumAxis j) (momentumAxis_norm j)
  have hv : (fun x => (b : ℂ) * v.val (SobolevMultiIndex.zero 1) (a⁻¹ • x)) =ᵐ[volume]
      (fun x => fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j)) :=
    ht.symm.trans hm
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure Spatial.EuclideanSpace3) pekarUnitChoquardScale_pos.ne').ae hv
  have hs := Lp.coeFn_smul a (v.val (SobolevMultiIndex.zero 1))
  filter_upwards [hp, hs] with x hx hs
  change (a • v.val (SobolevMultiIndex.zero 1) : Spatial.OnePhonon) x = _
  rw [hs]
  change (a : ℂ) * v.val (SobolevMultiIndex.zero 1) x = _
  rw [normalized_profile_direction, smul_smul, inv_mul_cancel₀ pekarUnitChoquardScale_pos.ne',
    one_smul] at hx
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pekarUnitChoquardAmplitude_pos.ne'
  have hvx : v.val (SobolevMultiIndex.zero 1) x =
      ((a⁻¹ : ℝ) : ℂ) * fderiv ℝ pekarCenteredRepresentative x (momentumAxis j) := by
    apply (mul_left_cancel₀ hb)
    simpa only [mul_assoc] using hx
  rw [hvx, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ pekarUnitChoquardScale_pos.ne', Complex.ofReal_one, one_mul]

lemma pekarPhysical_unit_kernel_iff (h : SobolevRealWeakSpace 1) :
    (∀ g : SobolevRealWeakSpace 1, pekarPhysicalLinearizedRealForm g h = 0) ↔
      (∀ g : SobolevRealWeakSpace 1,
        unitLinearizedRealForm g (pekarUnitLinearizedTransport h) = 0) := by
  constructor
  · intro hh g
    obtain ⟨k, rfl⟩ := pekarUnitLinearizedTransport_bijective.surjective g
    rw [pekarUnitLinearizedRealForm_scaling, hh k, mul_zero]
  · intro hh g
    have hz := hh (pekarUnitLinearizedTransport g)
    rw [pekarUnitLinearizedRealForm_scaling] at hz
    exact (mul_eq_zero.mp hz).resolve_left pekarUnitLinearizedFormScale_pos.ne'

/-- Physical PN in the exact real H¹ test-first convention. The three
vectors have the literal derivative representatives proved above. -/
theorem pekarPhysicalLinearizedRealForm_kernel_iff (h : SobolevRealWeakSpace 1) :
    (∀ g : SobolevRealWeakSpace 1, pekarPhysicalLinearizedRealForm g h = 0) ↔
      ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j • pekarCenteredRealDerivativeMode j := by
  rw [pekarPhysical_unit_kernel_iff, unitLinearizedRealForm_kernel_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => c j / pekarUnitChoquardScale, ?_⟩
    apply pekarUnitLinearizedTransport_bijective.injective
    change pekarUnitLinearizedTransportLinear h = pekarUnitLinearizedTransportLinear _
    rw [map_sum]
    change pekarUnitLinearizedTransport h = _
    rw [hc]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul, pekarCenteredRealDerivativeMode_transport, smul_smul,
      div_mul_cancel₀ _ pekarUnitChoquardScale_pos.ne']
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => c j * pekarUnitChoquardScale, ?_⟩
    change pekarUnitLinearizedTransportLinear _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul, pekarCenteredRealDerivativeMode_transport, smul_smul]

end Spatial.Analysis
