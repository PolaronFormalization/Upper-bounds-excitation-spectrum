import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingExponentialMoments
import ExcitationUpperBound.Fock.Number.NumberDampedWeyl

/-! Actual bounded preimages under number damping for finite squeezed trials. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical

namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

theorem exponentialDamping_parameter {κ : ℝ} (hκ : 0 ≤ κ) : |Real.exp (-κ)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hκ)

/-- The constructed exponential-number vector is a literal preimage of the
original finite squeezed state under the original sector damping. -/
theorem finiteSqueezingExponentialLift_damping
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (hsmall : κ * (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)) < 1) :
    numberDamping (Real.exp (-κ)) (exponentialDamping_parameter hκ)
      (finiteSqueezingExponentialLift b d hd1 κ v) = finiteModePhysicalDilation b d hd1 v.val := by
  apply lp.ext
  funext n
  rw [numberDamping_sector,
    finiteSqueezingExponentialLift_sector b d hd1 hβ hκ hd hgap htrace m v hv hsmall,
    smul_smul, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  have he : (n : ℝ)*(-κ)+κ*(n : ℝ) = 0 := by ring
  rw [he, Real.exp_zero, Complex.ofReal_one, one_smul]

/-- A fixed strictly positive exponential radius, independent of the number
of squeezed modes. -/
def finiteSqueezingExponentialRadius (β T : ℝ) (m : ℕ) : ℝ :=
  (4*finiteSqueezingMomentConstant β T*((m : ℝ)+1))⁻¹

theorem finiteSqueezingExponentialRadius_pos {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    0 < finiteSqueezingExponentialRadius β T m := by
  have hC : 0 < finiteSqueezingMomentConstant β T := by
    unfold finiteSqueezingMomentConstant
    positivity
  unfold finiteSqueezingExponentialRadius
  positivity

theorem finiteSqueezingExponentialRadius_product {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    finiteSqueezingExponentialRadius β T m *
      (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)) = 1/2 := by
  have hC : 0 < finiteSqueezingMomentConstant β T := by
    unfold finiteSqueezingMomentConstant
    positivity
  have hm : (m : ℝ)+1 ≠ 0 := by positivity
  unfold finiteSqueezingExponentialRadius
  field_simp
  <;> ring

/-- Uniform damping preimages for every finite squeezed vector: the radius
depends only on the common spectral gap, response trace and occupation bound. -/
theorem finiteSqueezing_exists_damping_preimage
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
    (hd1 : ∀ i, d i < 1) {β T : ℝ} (hβ : 0 < β)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, β ≤ 1-d i) (htrace : ∑ i, d i ≤ T)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val) :
    ∃ z : Spatial.Bosons.BosonicFockSpace,
      numberDamping (Real.exp (-finiteSqueezingExponentialRadius β T m))
        (exponentialDamping_parameter
          (finiteSqueezingExponentialRadius_pos hβ
            ((Finset.sum_nonneg (fun i _ => hd i)).trans htrace) m).le) z =
        finiteModePhysicalDilation b d hd1 v.val ∧
      ‖z‖ ≤ 2*‖finiteModePhysicalDilation b d hd1 v.val‖ := by
  have hT : 0 ≤ T := (Finset.sum_nonneg (fun i _ => hd i)).trans htrace
  have hκ := (finiteSqueezingExponentialRadius_pos hβ hT m).le
  have hsmall : finiteSqueezingExponentialRadius β T m *
      (2*finiteSqueezingMomentConstant β T*((m : ℝ)+1)) < 1 := by
    rw [finiteSqueezingExponentialRadius_product hβ hT m]
    norm_num
  refine ⟨finiteSqueezingExponentialLift b d hd1 (finiteSqueezingExponentialRadius β T m) v,
    finiteSqueezingExponentialLift_damping b d hd1 hβ hκ hd hgap htrace m v hv hsmall, ?_⟩
  have h := finiteSqueezingExponentialLift_norm_le b d hd1 hβ hκ hd hgap htrace m v hv hsmall
  rw [finiteSqueezingExponentialRadius_product hβ hT m] at h
  simpa only [LinearIsometryEquiv.norm_map, show (1-(1/2 : ℝ))⁻¹=2 by norm_num] using h

end Spatial.Bosons
