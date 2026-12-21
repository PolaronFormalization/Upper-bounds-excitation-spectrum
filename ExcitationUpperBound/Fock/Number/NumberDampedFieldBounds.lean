import ExcitationUpperBound.Fock.Number.NumberDampedField
import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleTranslationDerivative

/-! Uniform localization survives an actual ordinary field insertion. -/

noncomputable section

namespace Spatial.Bosons

open scoped InnerProductSpace

/-- The explicit finite preimage coefficient after one field. -/
def numberDampedFieldConstant (r : ℝ) : ℝ :=
  (r+r⁻¹)*numberDampingHalfConstant r

theorem numberDampedFieldConstant_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ numberDampedFieldConstant r :=
  mul_nonneg (add_nonneg hr (inv_nonneg.mpr hr)) (numberDampingHalfConstant_nonneg r)

theorem numberDampedFieldPreimage_norm (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Spatial.Bosons.OneBoson) (z : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDampedFieldPreimage r hr0 hr1 f z‖ ≤
      numberDampedFieldConstant r*‖f‖*‖z‖ := by
  let v := numberDampingHalfMap r hr0 hr1 z
  have ha : ‖ordinaryAnnihilationHalfMap f v‖ ≤ ‖f‖*(numberDampingHalfConstant r*‖z‖) :=
    (ordinaryAnnihilationHalfLinear_norm f v).trans
      (mul_le_mul_of_nonneg_left (numberDampingHalfMap_norm r hr0 hr1 z) (norm_nonneg _))
  have hc : ‖ordinaryCreationHalfMap f v‖ ≤ ‖f‖*(numberDampingHalfConstant r*‖z‖) := by
    apply ((ordinaryCreationHalfMap f).le_opNorm v).trans
    exact mul_le_mul (ordinaryCreationHalfMap_norm_le f) (numberDampingHalfMap_norm r hr0 hr1 z)
      (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ‖(r:ℂ) • ordinaryAnnihilationHalfMap f v‖ +
        ‖((r⁻¹:ℝ):ℂ) • ordinaryCreationHalfMap f v‖ := norm_add_le _ _
    _ ≤ r*(‖f‖*(numberDampingHalfConstant r*‖z‖)) +
        r⁻¹*(‖f‖*(numberDampingHalfConstant r*‖z‖)) := by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Real.norm_of_nonneg (inv_nonneg.mpr hr0)]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hr0)
        (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hr0))
    _ = _ := by unfold numberDampedFieldConstant; ring

/-- Actual field-inserted Weyl matrix elements have Gaussian damping in
all displacement directions, uniformly over arbitrary Fock translations. -/
theorem numberDamped_field_translated_weyl_inner_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (f g : Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (u v : PhononNumberFormGraph)
    (z w : Spatial.Bosons.BosonicFockSpace)
    (hu : numberDomainEmbedding (1/2) (by norm_num) u =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) z)
    (hv : numberDomainEmbedding (1/2) (by norm_num) v =
      numberDamping (r*r) (by rw [abs_mul, abs_of_pos hr0]; nlinarith) w) :
    ‖⟪ordinaryFieldHalfMap f u, fockTranslation b y
        (Spatial.Bosons.weylUnitary g (numberDomainEmbedding (1/2) (by norm_num) v))⟫_ℂ‖ ≤
      numberDampedFieldConstant r*‖f‖*
        Real.exp (-((1-r^2)/(2*(1+r^2))*‖g‖^2))*‖z‖*‖w‖ := by
  have hr : |r| ≤ 1 := by rw [abs_of_pos hr0]; exact hr1.le
  have hv' : numberDomainEmbedding (1/2) (by norm_num) v =
      numberDamping r hr (numberDamping r hr w) := by rw [numberDamping_mul]; exact hv
  rw [← numberDampedFieldPreimage_identity r hr0 hr1 f z u hu, hv']
  have h := numberDamping_translated_weyl_inner_bound b r hr y g
    (numberDampedFieldPreimage r hr0.le hr1 f z) (numberDamping r hr w)
  apply h.trans
  calc
    _ ≤ Real.exp (-((1-r^2)/(2*(1+r^2))*‖g‖^2)) *
        (numberDampedFieldConstant r*‖f‖*‖z‖)*‖w‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (numberDampedFieldPreimage_norm r hr0.le hr1 f z)
        (Real.exp_pos _).le) (numberDamping_norm_apply_le r hr w)
        (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (numberDampedFieldConstant_nonneg hr0.le) (norm_nonneg _)) (norm_nonneg _)))
    _ = _ := by ring

end Spatial.Bosons
