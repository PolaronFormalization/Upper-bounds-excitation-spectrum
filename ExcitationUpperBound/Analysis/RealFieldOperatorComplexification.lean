import Mathlib.Analysis.InnerProductSpace.Positive
import ExcitationUpperBound.Pekar.Hessian.HessianRealFieldCoordinates
import ExcitationUpperBound.Analysis.RationalBoxComplexBasis

/-! The source complexification on the actual L² field, using its original
real and imaginary coordinates and canonical real-field inclusion. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Actual real part on complex field classes. -/
def complexFieldRealPart : Spatial.OnePhonon →L[ℝ] F := Complex.reCLM.compLpL 2 volume
/-- Actual imaginary part on complex field classes. -/
def complexFieldImaginaryPart : Spatial.OnePhonon →L[ℝ] F := Complex.imCLM.compLpL 2 volume

lemma complexFieldRealPart_ae (f : Spatial.OnePhonon) :
    complexFieldRealPart f =ᵐ[volume] (fun x => (f x).re) :=
  Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) f

lemma complexFieldImaginaryPart_ae (f : Spatial.OnePhonon) :
    complexFieldImaginaryPart f =ᵐ[volume] (fun x => (f x).im) :=
  Complex.imCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) f

lemma complexField_decomposition (f : Spatial.OnePhonon) :
    f = hessianRealFieldInclusion (complexFieldRealPart f) +
      Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hessianRealFieldInclusion (complexFieldRealPart f))
      (Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart f)),
    Lp.coeFn_smul Complex.I (hessianRealFieldInclusion (complexFieldImaginaryPart f)),
    hessianRealFieldInclusion_ae (complexFieldRealPart f),
    hessianRealFieldInclusion_ae (complexFieldImaginaryPart f),
    complexFieldRealPart_ae f,
    complexFieldImaginaryPart_ae f]
    with x hadd hsmul ha hb hre him
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [ha,hb,hre,him]
  apply Complex.ext <;> simp [smul_eq_mul]

/-- Pythagoras for the source's actual real/imaginary field representation. -/
lemma norm_realField_complex_sum_sq (u v : F) :
    ‖hessianRealFieldInclusion u + Complex.I • hessianRealFieldInclusion v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,hessianRealFieldInclusion_inner,
    norm_hessianRealFieldInclusion,norm_smul,norm_hessianRealFieldInclusion]
  simp only [Complex.norm_I,one_mul,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero]
  change ‖u‖ ^ 2 + 2 * (Complex.I * (⟪u,v⟫_ℝ : ℂ)).re + ‖v‖ ^ 2 = _
  simp

lemma norm_complexField_parts_sq (f : Spatial.OnePhonon) :
    ‖f‖ ^ 2 = ‖complexFieldRealPart f‖ ^ 2 + ‖complexFieldImaginaryPart f‖ ^ 2 := by
  conv_lhs => rw [complexField_decomposition f]
  exact norm_realField_complex_sum_sq _ _

lemma complexFieldRealPart_inclusion (u : F) :
    complexFieldRealPart (hessianRealFieldInclusion u) = u := by
  apply Lp.ext
  filter_upwards [complexFieldRealPart_ae (hessianRealFieldInclusion u),
    hessianRealFieldInclusion_ae u] with x hx hu
  change complexFieldRealPart (hessianRealFieldInclusion u) x = u x
  rw [hx,hu]
  rfl

lemma complexFieldImaginaryPart_inclusion (u : F) :
    complexFieldImaginaryPart (hessianRealFieldInclusion u) = 0 := by
  apply Lp.ext
  filter_upwards [complexFieldImaginaryPart_ae (hessianRealFieldInclusion u),
    hessianRealFieldInclusion_ae u,Lp.coeFn_zero ℝ 2 (volume : Measure Spatial.EuclideanSpace3)]
    with x hx hu hz
  change complexFieldImaginaryPart (hessianRealFieldInclusion u) x = (0 : F) x
  rw [hx,hu,hz]
  rfl

lemma complexFieldRealPart_I_smul (f : Spatial.OnePhonon) :
    complexFieldRealPart (Complex.I • f) = -complexFieldImaginaryPart f := by
  apply Lp.ext
  filter_upwards [complexFieldRealPart_ae (Complex.I • f),complexFieldImaginaryPart_ae f,
    Lp.coeFn_smul Complex.I f,Lp.coeFn_neg (complexFieldImaginaryPart f)] with x ha hb hc hd
  rw [ha,hd]
  simp only [Pi.neg_apply]
  rw [hb,hc]
  simp [Complex.mul_re]

lemma complexFieldImaginaryPart_I_smul (f : Spatial.OnePhonon) :
    complexFieldImaginaryPart (Complex.I • f) = complexFieldRealPart f := by
  apply Lp.ext
  filter_upwards [complexFieldImaginaryPart_ae (Complex.I • f),complexFieldRealPart_ae f,
    Lp.coeFn_smul Complex.I f] with x ha hb hc
  rw [ha,hb,hc]
  simp [Complex.mul_im]

/-- The real-linear expression underlying the source complex extension. -/
def realFieldOperatorExtension (A : F →L[ℝ] F) : Spatial.OnePhonon →L[ℝ] Spatial.OnePhonon :=
  hessianRealFieldInclusion.comp (A.comp complexFieldRealPart) +
    Complex.I • hessianRealFieldInclusion.comp (A.comp complexFieldImaginaryPart)

lemma realFieldOperatorExtension_apply (A : F →L[ℝ] F) (f : Spatial.OnePhonon) :
    realFieldOperatorExtension A f = hessianRealFieldInclusion (A (complexFieldRealPart f)) +
      Complex.I • hessianRealFieldInclusion (A (complexFieldImaginaryPart f)) := rfl

lemma realFieldOperatorExtension_I_smul (A : F →L[ℝ] F) (f : Spatial.OnePhonon) :
    realFieldOperatorExtension A (Complex.I • f) = Complex.I • realFieldOperatorExtension A f := by
  simp only [realFieldOperatorExtension_apply,complexFieldRealPart_I_smul,
    complexFieldImaginaryPart_I_smul,map_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

private lemma complexField_smul_parts (z : ℂ) (f : Spatial.OnePhonon) :
    z • f = z.re • f + z.im • (Complex.I • f) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ)*Complex.I := by apply Complex.ext <;> simp
  calc
    z • f = ((z.re : ℂ)+(z.im : ℂ)*Complex.I) • f := congrArg (fun c : ℂ => c • f) hz
    _ = _ := by rw [add_smul,mul_smul]; rfl

lemma realFieldOperatorExtension_complex_smul (A : F →L[ℝ] F) (z : ℂ) (f : Spatial.OnePhonon) :
    realFieldOperatorExtension A (z • f) = z • realFieldOperatorExtension A f := by
  calc
    _ = realFieldOperatorExtension A (z.re • f + z.im • (Complex.I • f)) :=
      congrArg (realFieldOperatorExtension A) (complexField_smul_parts z f)
    _ = z.re • realFieldOperatorExtension A f + z.im • (Complex.I • realFieldOperatorExtension A f) := by
      rw [map_add,map_smul,map_smul,realFieldOperatorExtension_I_smul]
    _ = _ := (complexField_smul_parts z (realFieldOperatorExtension A f)).symm

/-- The actual bounded complex-linear extension A_C(u+iv)=Au+iAv. -/
def realFieldOperatorComplexification (A : F →L[ℝ] F) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon where
  toFun := realFieldOperatorExtension A
  map_add' := (realFieldOperatorExtension A).map_add
  map_smul' := realFieldOperatorExtension_complex_smul A
  cont := (realFieldOperatorExtension A).continuous

lemma realFieldOperatorComplexification_apply (A : F →L[ℝ] F) (f : Spatial.OnePhonon) :
    realFieldOperatorComplexification A f = hessianRealFieldInclusion (A (complexFieldRealPart f)) +
      Complex.I • hessianRealFieldInclusion (A (complexFieldImaginaryPart f)) := rfl

lemma realFieldOperatorComplexification_inclusion (A : F →L[ℝ] F) (u : F) :
    realFieldOperatorComplexification A (hessianRealFieldInclusion u) = hessianRealFieldInclusion (A u) := by
  simp only [realFieldOperatorComplexification_apply,complexFieldRealPart_inclusion,
    complexFieldImaginaryPart_inclusion,map_zero,smul_zero,add_zero]

lemma realFieldOperatorComplexification_realPart (A : F →L[ℝ] F) (f : Spatial.OnePhonon) :
    complexFieldRealPart (realFieldOperatorComplexification A f) = A (complexFieldRealPart f) := by
  simp only [realFieldOperatorComplexification_apply,map_add,complexFieldRealPart_I_smul,
    complexFieldRealPart_inclusion,complexFieldImaginaryPart_inclusion,neg_zero,add_zero]

lemma realFieldOperatorComplexification_imaginaryPart (A : F →L[ℝ] F) (f : Spatial.OnePhonon) :
    complexFieldImaginaryPart (realFieldOperatorComplexification A f) = A (complexFieldImaginaryPart f) := by
  simp only [realFieldOperatorComplexification_apply,map_add,complexFieldImaginaryPart_I_smul,
    complexFieldRealPart_inclusion,complexFieldImaginaryPart_inclusion,zero_add]

lemma realFieldOperatorComplexification_injective (A : F →L[ℝ] F) (hi : Function.Injective A) :
    Function.Injective (realFieldOperatorComplexification A) := by
  intro f g he
  have hr := congrArg complexFieldRealPart he
  have hm := congrArg complexFieldImaginaryPart he
  simp only [realFieldOperatorComplexification_realPart] at hr
  simp only [realFieldOperatorComplexification_imaginaryPart] at hm
  calc
    f = _ := complexField_decomposition f
    _ = hessianRealFieldInclusion (complexFieldRealPart g) +
        Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart g) := by rw [hi hr,hi hm]
    _ = g := (complexField_decomposition g).symm

lemma realFieldOperatorComplexification_compact (A : F →L[ℝ] F) (hc : IsCompactOperator A) :
    IsCompactOperator (realFieldOperatorComplexification A) := by
  have hr := (hc.clm_comp hessianRealFieldInclusion).comp_clm complexFieldRealPart
  have hm := ((hc.clm_comp hessianRealFieldInclusion).comp_clm complexFieldImaginaryPart).smul Complex.I
  exact hr.add hm

/-- The complex extension has exactly the real operator norm. -/
theorem realFieldOperatorComplexification_norm (A : F →L[ℝ] F) :
    ‖realFieldOperatorComplexification A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro f
    have hr := mul_self_le_mul_self (norm_nonneg (A (complexFieldRealPart f)))
      (A.le_opNorm (complexFieldRealPart f))
    have hi := mul_self_le_mul_self (norm_nonneg (A (complexFieldImaginaryPart f)))
      (A.le_opNorm (complexFieldImaginaryPart f))
    have hp := congrArg (fun t : ℝ => ‖A‖ ^ 2 * t) (norm_complexField_parts_sq f)
    have hn : ‖realFieldOperatorComplexification A f‖ ^ 2 ≤ (‖A‖ * ‖f‖) ^ 2 := by
      rw [realFieldOperatorComplexification_apply,norm_realField_complex_sum_sq]
      nlinarith [hr,hi,hp]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mp hn
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (realFieldOperatorComplexification A))
    intro u
    have h := (realFieldOperatorComplexification A).le_opNorm (hessianRealFieldInclusion u)
    rw [realFieldOperatorComplexification_inclusion,norm_hessianRealFieldInclusion,
      norm_hessianRealFieldInclusion] at h
    exact h

/-- Symmetry extends from real inputs by the exact complex coordinate expansion. -/
theorem realFieldOperatorComplexification_symmetric (A : F →L[ℝ] F) (hA : A.IsSymmetric) :
    (realFieldOperatorComplexification A).IsSymmetric := by
  have hs (u v : F) :
      ⟪realFieldOperatorComplexification A (hessianRealFieldInclusion u),hessianRealFieldInclusion v⟫_ℂ =
        ⟪hessianRealFieldInclusion u,realFieldOperatorComplexification A (hessianRealFieldInclusion v)⟫_ℂ := by
    rw [realFieldOperatorComplexification_inclusion,realFieldOperatorComplexification_inclusion,
      hessianRealFieldInclusion_inner,hessianRealFieldInclusion_inner]
    exact congrArg (fun t : ℝ => (t : ℂ)) (hA u v)
  intro f g
  change ⟪realFieldOperatorComplexification A f,g⟫_ℂ = ⟪f,realFieldOperatorComplexification A g⟫_ℂ
  conv_lhs => rw [complexField_decomposition f,complexField_decomposition g]
  conv_rhs => rw [complexField_decomposition f,complexField_decomposition g]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,hs]

lemma realFieldOperatorComplexification_selfAdjoint (A : F →L[ℝ] F) (hA : A.IsSymmetric) :
    IsSelfAdjoint (realFieldOperatorComplexification A) :=
  (realFieldOperatorComplexification_symmetric A hA).isSelfAdjoint

/-- Positivity is preserved on the original complex L² space. -/
theorem realFieldOperatorComplexification_positive (A : F →L[ℝ] F) (hA : A.IsPositive) :
    (realFieldOperatorComplexification A).IsPositive := by
  refine ⟨realFieldOperatorComplexification_symmetric A hA.isSymmetric,?_⟩
  intro f
  have hr := hA.inner_nonneg_left (complexFieldRealPart f)
  have hi := hA.inner_nonneg_left (complexFieldImaginaryPart f)
  change 0 ≤ (⟪realFieldOperatorComplexification A f,f⟫_ℂ).re
  rw [complexField_decomposition f]
  simp only [map_add,map_smul,realFieldOperatorComplexification_inclusion,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,hessianRealFieldInclusion_inner]
  simpa [Complex.mul_re] using add_nonneg hr hi

/-- A real eigenvalue equation splits into exactly its two real equations. -/
theorem realFieldOperatorComplexification_eigenvector_iff (A : F →L[ℝ] F)
    (μ : ℝ) (f : Spatial.OnePhonon) :
    realFieldOperatorComplexification A f = (μ : ℂ) • f ↔
      A (complexFieldRealPart f) = μ • complexFieldRealPart f ∧
      A (complexFieldImaginaryPart f) = μ • complexFieldImaginaryPart f := by
  change realFieldOperatorComplexification A f = μ • f ↔ _
  constructor
  · intro he
    have hr := congrArg complexFieldRealPart he
    have hi := congrArg complexFieldImaginaryPart he
    simp only [realFieldOperatorComplexification_realPart,map_smul] at hr
    simp only [realFieldOperatorComplexification_imaginaryPart,map_smul] at hi
    exact ⟨hr,hi⟩
  · rintro ⟨hr,hi⟩
    have hR : complexFieldRealPart (realFieldOperatorComplexification A f) =
        complexFieldRealPart (μ • f) := by rw [realFieldOperatorComplexification_realPart,map_smul,hr]
    have hI : complexFieldImaginaryPart (realFieldOperatorComplexification A f) =
        complexFieldImaginaryPart (μ • f) := by rw [realFieldOperatorComplexification_imaginaryPart,map_smul,hi]
    calc
      _ = _ := complexField_decomposition (realFieldOperatorComplexification A f)
      _ = hessianRealFieldInclusion (complexFieldRealPart (μ • f)) +
          Complex.I • hessianRealFieldInclusion (complexFieldImaginaryPart (μ • f)) := by rw [hR,hI]
      _ = _ := (complexField_decomposition (μ • f)).symm

/-- Any total original real family remains total after the canonical inclusion. -/
theorem realFieldFamily_complex_total {ι : Type*} (e : ι → F)
    (ht : ∀ u : F, (∀ i, ⟪e i,u⟫_ℝ = 0) → u = 0)
    (f : Spatial.OnePhonon) (hf : ∀ i, ⟪hessianRealFieldInclusion (e i),f⟫_ℂ = 0) : f = 0 := by
  have hparts (i : ι) : ⟪e i,complexFieldRealPart f⟫_ℝ = 0 ∧
      ⟪e i,complexFieldImaginaryPart f⟫_ℝ = 0 := by
    have h := hf i
    rw [complexField_decomposition f,inner_add_right,inner_smul_right,
      hessianRealFieldInclusion_inner,hessianRealFieldInclusion_inner] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,sub_zero] at hr hi
    exact ⟨hr,hi⟩
  have hr := ht (complexFieldRealPart f) (fun i => (hparts i).1)
  have hi := ht (complexFieldImaginaryPart f) (fun i => (hparts i).2)
  rw [complexField_decomposition f,hr,hi,map_zero,smul_zero,add_zero]

lemma complexFieldInclusion_inner_parts (u : F) (f : Spatial.OnePhonon) :
    ⟪hessianRealFieldInclusion u,f⟫_ℂ = (⟪u,complexFieldRealPart f⟫_ℝ : ℂ) +
      Complex.I * (⟪u,complexFieldImaginaryPart f⟫_ℝ : ℂ) := by
  conv_lhs => rw [complexField_decomposition f]
  rw [inner_add_right,inner_smul_right,hessianRealFieldInclusion_inner,hessianRealFieldInclusion_inner]

lemma complexFieldInclusion_inner_eq_zero_iff (u : F) (f : Spatial.OnePhonon) :
    ⟪hessianRealFieldInclusion u,f⟫_ℂ = 0 ↔
      ⟪u,complexFieldRealPart f⟫_ℝ = 0 ∧ ⟪u,complexFieldImaginaryPart f⟫_ℝ = 0 := by
  rw [complexFieldInclusion_inner_parts,Complex.ext_iff]
  simp

/-- Every finite real eigenspace has complexification of exactly the same
complex dimension; the two coordinate equations supply spanning. -/
theorem realFieldOperatorComplexification_eigenspace_dimension (A : F →L[ℝ] F) (μ : ℝ)
    [FiniteDimensional ℝ (Module.End.eigenspace A.toLinearMap μ)] :
    FiniteDimensional ℂ (Module.End.eigenspace (realFieldOperatorComplexification A).toLinearMap (μ : ℂ)) ∧
      Module.finrank ℂ (Module.End.eigenspace (realFieldOperatorComplexification A).toLinearMap (μ : ℂ)) =
        Module.finrank ℝ (Module.End.eigenspace A.toLinearMap μ) := by
  classical
  let S := Module.End.eigenspace A.toLinearMap μ
  let T := Module.End.eigenspace (realFieldOperatorComplexification A).toLinearMap (μ : ℂ)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  clear_value b
  let v : Fin (Module.finrank ℝ S) → T := fun i =>
    ⟨hessianRealFieldInclusion (b i).val,by
      apply Module.End.mem_eigenspace_iff.mpr
      change realFieldOperatorComplexification A (hessianRealFieldInclusion (b i).val) =
        (μ : ℂ) • hessianRealFieldInclusion (b i).val
      rw [realFieldOperatorComplexification_inclusion]
      have he : A (b i).val = μ • (b i).val := Module.End.mem_eigenspace_iff.mp (b i).property
      rw [he]
      exact hessianRealFieldInclusion.map_smul μ (b i).val⟩
  have honR : Orthonormal ℝ (fun i => (b i).val) :=
    ⟨fun i => b.orthonormal.norm_eq_one i,fun _ _ h => b.orthonormal.inner_eq_zero h⟩
  have honC := orthonormal_hessianRealFieldInclusion _ honR
  have hon : Orthonormal ℂ v :=
    ⟨fun i => honC.norm_eq_one i,fun _ _ h => honC.inner_eq_zero h⟩
  have htotal (f : T) (hf : ∀ i, ⟪v i,f⟫_ℂ = 0) : f = 0 := by
    have he : realFieldOperatorComplexification A f.val = (μ : ℂ) • f.val :=
      Module.End.mem_eigenspace_iff.mp f.property
    have hp := (realFieldOperatorComplexification_eigenvector_iff A μ f.val).mp he
    let u : S := ⟨complexFieldRealPart f.val,Module.End.mem_eigenspace_iff.mpr hp.1⟩
    let w : S := ⟨complexFieldImaginaryPart f.val,Module.End.mem_eigenspace_iff.mpr hp.2⟩
    have hparts (i : Fin (Module.finrank ℝ S)) :
        ⟪(b i).val,complexFieldRealPart f.val⟫_ℝ = 0 ∧
          ⟪(b i).val,complexFieldImaginaryPart f.val⟫_ℝ = 0 :=
      (complexFieldInclusion_inner_eq_zero_iff (b i).val f.val).mp (hf i)
    have hu : u = 0 := by
      apply b.repr.injective
      ext i
      calc
        b.repr u i = ⟪b i,u⟫_ℝ := b.repr_apply_apply u i
        _ = 0 := (hparts i).1
        _ = b.repr 0 i := by simp
    have hw : w = 0 := by
      apply b.repr.injective
      ext i
      calc
        b.repr w i = ⟪b i,w⟫_ℝ := b.repr_apply_apply w i
        _ = 0 := (hparts i).2
        _ = b.repr 0 i := by simp
    have hR : complexFieldRealPart f.val = 0 := congrArg Subtype.val hu
    have hI : complexFieldImaginaryPart f.val = 0 := congrArg Subtype.val hw
    apply Subtype.ext
    rw [complexField_decomposition f.val,hR,hI,map_zero,smul_zero,add_zero]
    rfl
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    change f = 0
    apply htotal f
    intro i
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨i,rfl⟩)
  let bC := OrthonormalBasis.mkOfOrthogonalEqBot hon hspan
  letI : FiniteDimensional ℂ T := Module.Finite.of_basis bC.toBasis
  refine ⟨inferInstance,?_⟩
  rw [Module.finrank_eq_card_basis bC.toBasis]
  simp
  rfl

end Spatial.Analysis
