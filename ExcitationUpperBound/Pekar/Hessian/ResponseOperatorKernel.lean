import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorKernelModes
import ExcitationUpperBound.Pekar.ConstrainedHessianKernel
import ExcitationUpperBound.Pekar.Electron.ElectronRealImaginaryForms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The kernel of the Hessian 1 − K consists of translations. The response
injects that kernel into the three-dimensional real electron translation
span; the already proved rank-three field inclusion then gives equality. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

private lemma real_inner_eq_re (x y : Spatial.OnePhonon) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at hc
  linarith

private def realInclusion : SobolevRealWeakSpace 1 →ₗ[ℝ] SobolevWeakSpace 1 where
  toFun := SobolevRealWeakSpace.toComplex
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def electronTranslationSpace : Submodule ℝ (SobolevWeakSpace 1) :=
  Submodule.span ℝ (Set.range (fun j : Fin 3 =>
    SobolevRealWeakSpace.toComplex (pekarCenteredRealDerivativeMode j)))

private instance : FiniteDimensional ℝ electronTranslationSpace :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma electronTranslationSpace_finrank :
    Module.finrank ℝ electronTranslationSpace ≤ 3 := by
  exact finrank_range_le_card (R := ℝ) (fun j : Fin 3 =>
    SobolevRealWeakSpace.toComplex (pekarCenteredRealDerivativeMode j))

private lemma complex_tangent_parts (z : SobolevWeakSpace 1)
    (ho : ⟪z.val (SobolevMultiIndex.zero 1),
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0)
    (h k : SobolevRealWeakSpace 1)
    (hz : z = SobolevRealWeakSpace.toComplex h + Complex.I • SobolevRealWeakSpace.toComplex k) :
    ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1)⟫_ℝ = 0 ∧
    ⟪(SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1),
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 := by
  let u := SobolevRealWeakSpace.toComplex h
  let v := SobolevRealWeakSpace.toComplex k
  let q := pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
  have hu := L2.inner_im_eq_zero_of_ae_real (u.val (SobolevMultiIndex.zero 1)) q
    (SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1))
    (SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer (SobolevMultiIndex.zero 1))
  have hv := L2.inner_im_eq_zero_of_ae_real (v.val (SobolevMultiIndex.zero 1)) q
    (SobolevRealWeakSpace.coordinate_ae_real k (SobolevMultiIndex.zero 1))
    (SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer (SobolevMultiIndex.zero 1))
  have hc : (u + Complex.I • v).val (SobolevMultiIndex.zero 1) =
      u.val (SobolevMultiIndex.zero 1) + Complex.I • v.val (SobolevMultiIndex.zero 1) := by
    have ha := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_add u (Complex.I • v)
    have hs := (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).map_smul Complex.I v
    exact ha.trans (congrArg (fun w : Spatial.OnePhonon => u.val (SobolevMultiIndex.zero 1) + w) hs)
  change ⟪z.val (SobolevMultiIndex.zero 1), q⟫_ℂ = 0 at ho
  rw [hz, hc, inner_add_left, inner_smul_left] at ho
  have hr := congrArg Complex.re ho
  have hi := congrArg Complex.im ho
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.conj_I, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, hu, hv, neg_zero, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, Complex.zero_re, Complex.zero_im] at hr hi
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm, real_inner_eq_re]
    exact hr
  · apply Complex.ext
    · have hi0 : (⟪v.val (SobolevMultiIndex.zero 1), q⟫_ℂ).re = 0 := by linarith [hi]
      with_unfolding_all exact hi0
    · exact hv

/-- The complex tangent null vector is in the real translation span: the
imaginary component vanishes by the genuine electron gap. -/
private theorem complex_quartic_kernel (z : SobolevWeakSpace 1)
    (ho : ⟪z.val (SobolevMultiIndex.zero 1),
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0)
    (hzero : pekarQuarticQ z = 0) : z ∈ electronTranslationSpace := by
  obtain ⟨h,k,hz,_,_⟩ := exists_pekarTangentChart_real_imag z
  obtain ⟨hh,hk⟩ := complex_tangent_parts z ho h k hz
  have hn := pekarQuarticQ_nonneg (SobolevRealWeakSpace.toComplex h) hh
  rw [← pekarPhysicalLinearizedRealForm_self] at hn
  have ha := pekarElectronForm_nonneg pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy (SobolevRealWeakSpace.toComplex k)
  have hs := pekarQuarticQ_real_imag_split h k
  rw [← hz, hzero] at hs
  have hkzero : pekarElectronForm pekarCenteredMinimizer (SobolevRealWeakSpace.toComplex k) = 0 := by
    linarith
  have hhzero : pekarPhysicalLinearizedRealForm h h = 0 := by linarith
  obtain ⟨γ,hγ,hgap⟩ := exists_pekarElectronForm_l2_gap pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
  have hg := hgap (SobolevRealWeakSpace.toComplex k) hk
  rw [hkzero] at hg
  have hnorm : ‖(SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)‖ = 0 := by
    have hsq := nonpos_of_mul_nonpos_right hg hγ
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hk0 : SobolevRealWeakSpace.toComplex k = 0 := by
    apply sobolevWeakSpace_zeroth_injective 1
    change (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1) = 0
    exact norm_eq_zero.mp hnorm
  rw [hk0, smul_zero, add_zero] at hz
  obtain ⟨c,hc⟩ := (constrainedHessian_kernel_iff h).mp ⟨hh,hhzero⟩
  rw [hz, hc]
  change realInclusion (∑ j : Fin 3, c j • pekarCenteredRealDerivativeMode j) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

private def fixedSpace : Submodule ℝ F :=
  (ContinuousLinearMap.id ℝ F - responseOperator).ker

private lemma fixed_eq (η : fixedSpace) : responseOperator η.val = η.val := by
  have h := η.property
  change η.val - responseOperator η.val = 0 at h
  exact (sub_eq_zero.mp h).symm

private lemma response_mem_translation (η : fixedSpace) :
    electronResponse η.val ∈ electronTranslationSpace := by
  let w := -electronResponse η.val
  have hw : w ∈ pekarElectronOrthogonal pekarCenteredMinimizer :=
    (pekarElectronOrthogonal pekarCenteredMinimizer).neg_mem (electronResponse_mem η.val)
  have ho := (mem_pekarElectronOrthogonal pekarCenteredMinimizer w).mp hw
  have hor : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      w.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0 := by
    rw [real_inner_comm, real_inner_eq_re, ho, Complex.zero_re]
  have hn := pekarQuarticQ_nonneg w hor
  have hs := hessian_electron_square w hw η.val
  rw [← pekarQuarticQ_eq_constrained] at hs
  simp only [w, neg_add_cancel, pekarElectronForm_zero, zero_add,
    fixed_eq η, real_inner_self_eq_norm_sq, sub_self] at hs
  have hz : pekarQuarticQ w = 0 := by
    nlinarith [sq_nonneg ‖hessianRealFieldInclusion η.val -
      (2 : ℝ) • sobolevCrossDensityField pekarCenteredMinimizer w‖]
  have hm := complex_quartic_kernel w ho hz
  have hh := electronTranslationSpace.neg_mem hm
  simpa only [w, neg_neg] using hh

private def kernelResponse : fixedSpace →ₗ[ℝ] electronTranslationSpace where
  toFun η := ⟨electronResponse η.val, response_mem_translation η⟩
  map_add' η ζ := Subtype.ext (electronResponse.map_add η.val ζ.val)
  map_smul' c η := Subtype.ext (electronResponse.map_smul c η.val)

private lemma kernelResponse_injective : Function.Injective kernelResponse := by
  intro η ζ he
  have hr := congrArg (fun z : electronTranslationSpace => z.val) he
  have hz : electronResponse (η.val - ζ.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hr
  have hk : responseOperator (η.val - ζ.val) = η.val - ζ.val := by
    rw [map_sub, fixed_eq η, fixed_eq ζ]
  have hd := responseOperator_diagonal (η.val - ζ.val)
  rw [hk, hz, pekarElectronForm_zero, real_inner_self_eq_norm_sq] at hd
  have hv : η.val - ζ.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hd)
  exact Subtype.ext (sub_eq_zero.mp hv)

/-- The kernel of 1 − K on the real field space is the span of the three translations. -/
theorem hessian_kernel_eq_translationSpace :
    (ContinuousLinearMap.id ℝ F - responseOperator).ker = hessianTranslationSpace := by
  have : FiniteDimensional ℝ fixedSpace := FiniteDimensional.of_injective
    kernelResponse kernelResponse_injective
  have hdim : Module.finrank ℝ fixedSpace ≤ 3 :=
    (LinearMap.finrank_le_finrank_of_injective kernelResponse_injective).trans electronTranslationSpace_finrank
  symm
  apply Submodule.eq_of_le_of_finrank_le (S₁ := hessianTranslationSpace)
    (S₂ := fixedSpace) hessianTranslationSpace_le_kernel
  change Module.finrank ℝ fixedSpace ≤ Module.finrank ℝ hessianTranslationSpace
  rw [finrank_hessianTranslationSpace]
  exact hdim

end Spatial.Analysis
