import ExcitationUpperBound.Fock.Number.NumberDampedFieldBounds
import ExcitationUpperBound.Fock.Number.NumberDampingFullGraph

/-! Gaussian bounds after individual original annihilation, creation,
and number-form insertions. Strict damping supplies every required domain. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem numberDamped_annihilation_preimage (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberFormGraph)
    (hu : numberDomainEmbedding (1/2) (by norm_num) u=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z) :
    numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)
      ((r:ℂ) • ordinaryAnnihilationHalfMap f (numberDampingHalfMap r hr0.le hr1 z))=
        ordinaryAnnihilationHalfMap f u := by
  rw [map_smul]
  apply (ordinaryAnnihilationHalfMap_damping r _ f _ u ?_).symm
  rw [numberDampingHalfMap_ambient,numberDamping_mul]
  exact hu

theorem numberDamped_creation_preimage (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberFormGraph)
    (hu : numberDomainEmbedding (1/2) (by norm_num) u=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z) :
    numberDamping r (by rw [abs_of_pos hr0]; exact hr1.le)
      (((r⁻¹:ℝ):ℂ) • ordinaryCreationHalfMap f (numberDampingHalfMap r hr0.le hr1 z))=
        ordinaryCreationHalfMap f u := by
  rw [map_smul]
  apply (ordinaryCreationHalfMap_damping r _ hr0.ne' f _ u ?_).symm
  rw [numberDampingHalfMap_ambient,numberDamping_mul]
  exact hu

theorem numberDamped_annihilation_preimage_norm (r : ℝ) (hr0 : 0≤r) (hr1 : r<1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖(r:ℂ) • ordinaryAnnihilationHalfMap f (numberDampingHalfMap r hr0 hr1 z)‖≤
      numberDampedFieldConstant r*‖f‖*‖z‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr0]
  have ha := (ordinaryAnnihilationHalfLinear_norm f (numberDampingHalfMap r hr0 hr1 z)).trans
    (mul_le_mul_of_nonneg_left (numberDampingHalfMap_norm r hr0 hr1 z) (norm_nonneg f))
  apply (mul_le_mul_of_nonneg_left ha hr0).trans
  unfold numberDampedFieldConstant
  nlinarith only [mul_nonneg (inv_nonneg.mpr hr0)
    (mul_nonneg (numberDampingHalfConstant_nonneg r) (mul_nonneg (norm_nonneg f) (norm_nonneg z)))]

theorem numberDamped_creation_preimage_norm (r : ℝ) (hr0 : 0≤r) (hr1 : r<1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖((r⁻¹:ℝ):ℂ) • ordinaryCreationHalfMap f (numberDampingHalfMap r hr0 hr1 z)‖≤
      numberDampedFieldConstant r*‖f‖*‖z‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr0)]
  have ha := ((ordinaryCreationHalfMap f).le_opNorm (numberDampingHalfMap r hr0 hr1 z)).trans
    (mul_le_mul (ordinaryCreationHalfMap_norm_le f) (numberDampingHalfMap_norm r hr0 hr1 z)
      (norm_nonneg _) (norm_nonneg f))
  apply (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hr0)).trans
  unfold numberDampedFieldConstant
  nlinarith only [mul_nonneg hr0
    (mul_nonneg (numberDampingHalfConstant_nonneg r) (mul_nonneg (norm_nonneg f) (norm_nonneg z)))]

theorem numberDamped_annihilation_translated_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (f g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph)
    (z w : Spatial.Bosons.BosonicFockSpace)
    (hu : numberDomainEmbedding (1/2) (by norm_num) u=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z) :
    ‖⟪ordinaryAnnihilationHalfMap f u,fockTranslation b y
      (Spatial.Bosons.weylUnitary g (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w))⟫_ℂ‖≤
      numberDampedFieldConstant r*‖f‖*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖g‖^2))*‖z‖*‖w‖ := by
  have hr : |r|≤1 := by rw [abs_of_pos hr0]; exact hr1.le
  rw [← numberDamped_annihilation_preimage r hr0 hr1 f z u hu,← numberDamping_mul r r hr hr w]
  have h := numberDamping_translated_weyl_inner_bound b r hr y g
    ((r:ℂ) • ordinaryAnnihilationHalfMap f (numberDampingHalfMap r hr0.le hr1 z))
    (numberDamping r hr w)
  exact h.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (numberDamped_annihilation_preimage_norm r hr0.le hr1 f z)
      (Real.exp_pos _).le) (numberDamping_norm_apply_le r hr w) (norm_nonneg _)
      (by positivity [numberDampedFieldConstant_nonneg hr0.le])).trans_eq (by ring))

theorem numberDamped_creation_translated_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (f g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph)
    (z w : Spatial.Bosons.BosonicFockSpace)
    (hu : numberDomainEmbedding (1/2) (by norm_num) u=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z) :
    ‖⟪ordinaryCreationHalfMap f u,fockTranslation b y
      (Spatial.Bosons.weylUnitary g (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w))⟫_ℂ‖≤
      numberDampedFieldConstant r*‖f‖*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖g‖^2))*‖z‖*‖w‖ := by
  have hr : |r|≤1 := by rw [abs_of_pos hr0]; exact hr1.le
  rw [← numberDamped_creation_preimage r hr0 hr1 f z u hu,← numberDamping_mul r r hr hr w]
  have h := numberDamping_translated_weyl_inner_bound b r hr y g
    (((r⁻¹:ℝ):ℂ) • ordinaryCreationHalfMap f (numberDampingHalfMap r hr0.le hr1 z))
    (numberDamping r hr w)
  exact h.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (numberDamped_creation_preimage_norm r hr0.le hr1 f z)
      (Real.exp_pos _).le) (numberDamping_norm_apply_le r hr w) (norm_nonneg _)
      (by positivity [numberDampedFieldConstant_nonneg hr0.le])).trans_eq (by ring))

theorem numberDamped_number_form_translated_weyl_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0<r) (hr1 : r<1)
    (g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (u v : PhononNumberFormGraph)
    (z w : Spatial.Bosons.BosonicFockSpace)
    (hu : numberDomainEmbedding (1/2) (by norm_num) u=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) z)
    (hv : numberDomainEmbedding (1/2) (by norm_num) v=fockTranslation b y
      (Spatial.Bosons.weylUnitary g (numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0]; nlinarith) w))) :
    ‖⟪numberHalfMap u,numberHalfMap v⟫_ℂ‖≤numberDampingHalfConstant r*
      Real.exp (-((1-r^2)/(2*(1+r^2))*‖g‖^2))*‖z‖*‖w‖ := by
  have hr : |r|≤1 := by rw [abs_of_pos hr0]; exact hr1.le
  have hrr0 : 0≤r*r := mul_nonneg hr0.le hr0.le
  have hrr1 : r*r<1 := by nlinarith
  let U := numberDampingGraphMap (r*r) hrr0 hrr1 z
  have hU : numberDomainEmbedding 1 zero_le_one U=numberDamping (r*r) _ z :=
    numberDampingGraphMap_ambient (r*r) hrr0 hrr1 z
  have he : numberGraphFormInclusion U=u := by
    apply numberFormGraph_embedding_injective
    rw [numberGraphFormInclusion_apply,numberGraphToFormGraph_embedding,hU,hu]
  rw [← he,numberGraph_form_pairing,← numberDampedNumberPreimage_identity r hr0 hr1 z U hU,
    hv,← numberDamping_mul r r hr hr w]
  have h := numberDamping_translated_weyl_inner_bound b r hr y g
    (numberDampingNumberMap r hr0.le hr1 z) (numberDamping r hr w)
  exact h.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (numberDampingNumberMap_norm r hr0.le hr1 z)
      (Real.exp_pos _).le) (numberDamping_norm_apply_le r hr w) (norm_nonneg _)
      (by positivity [numberDampingHalfConstant_nonneg r])).trans_eq (by ring))

end Spatial.Bosons
