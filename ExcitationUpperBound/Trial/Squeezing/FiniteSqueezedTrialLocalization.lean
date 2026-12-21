import ExcitationUpperBound.Trial.WeylGaussianDamping
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrialBounds

/-!
# Global localization of the actual finite squeezed trial vectors

The previously constructed exponential-number preimages are inserted into
the exact damped physical Weyl bound. The resulting Gaussian rate is
uniform over the number and choice of squeezed modes.
-/

noncomputable section

universe u

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

/-- A single positive Gaussian rate works for every actual finite squeezed
trial space with the prescribed gap, response trace, and occupation bound.
No covariance of a squeezing map with a Weyl operator is assumed. -/
theorem finiteSqueezedTrial_relative_kernel_bound {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) (K : Type u)
      (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
      (hd1 : ∀ i, d i < 1), (∀ i, 0 ≤ d i) → (∀ i, β ≤ 1 - d i) → (∑ i, d i ≤ T) →
      ∀ (v w : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector),
      HasParticleNumberAtMost m v.val → HasParticleNumberAtMost m w.val →
      ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      ‖⟪finiteModePhysicalDilation b d hd1 v.val,
        Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
          fockTranslation b₀ (-y)
            (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
              (finiteModePhysicalDilation b d hd1 w.val))⟫_ℂ‖ ≤
        4 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
          ‖finiteModePhysicalDilation b d hd1 v.val‖ *
          ‖finiteModePhysicalDilation b d hd1 w.val‖ := by
  let κ := finiteSqueezingExponentialRadius β T m
  have hκ : 0 < κ := finiteSqueezingExponentialRadius_pos hβ hT m
  have hr : |Real.exp (-κ)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ)
  obtain ⟨c, hc, hkernel⟩ := pekarRelativeWeylKernel_gaussian_bound b₀ (Real.exp (-κ)) hr
  refine ⟨c, hc, ?_⟩
  intro M K b d hd1 hd hgap htrace v w hv hw α P y
  obtain ⟨zv, hzv, hnv⟩ := finiteSqueezing_exists_damping_preimage b d hd1 hβ hd hgap htrace m v hv
  obtain ⟨zw, hzw, hnw⟩ := finiteSqueezing_exists_damping_preimage b d hd1 hβ hd hgap htrace m w hw
  have h := hkernel α P y zv zw
  change numberDamping (Real.exp (-κ)) _ zv = finiteModePhysicalDilation b d hd1 v.val at hzv
  change numberDamping (Real.exp (-κ)) _ zw = finiteModePhysicalDilation b d hd1 w.val at hzw
  rw [hzv, hzw] at h
  have hn := mul_le_mul hnv hnw (norm_nonneg zw) (by positivity)
  calc
    _ ≤ Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * ‖zv‖ * ‖zw‖ := h
    _ = Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * (‖zv‖ * ‖zw‖) := by ring
    _ ≤ Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
        ((2 * ‖finiteModePhysicalDilation b d hd1 v.val‖) *
          (2 * ‖finiteModePhysicalDilation b d hd1 w.val‖)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = _ := by ring

/-- Uniform global localization of the entire actual finite coefficient
space, simultaneously for every additional Fock translation. -/
theorem finiteSqueezedTrialMap_translated_kernel_bound {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M q : ℕ) (K : Type u)
      (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (d : Fin M → ℝ)
      (hd1 : ∀ i, d i < 1), (∀ i, 0 ≤ d i) → (∀ i, β ≤ 1 - d i) → (∑ i, d i ≤ T) →
      ∀ (x : Fin q → (Fin M ⊕ K →₀ ℕ)),
      (∀ i, (x i).sum (fun _ k => k) ≤ m) → ∀ (v w : Fin q → ℂ)
      (α : ℝ) (P y z : Spatial.EuclideanSpace3),
      ‖⟪numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v),
        fockTranslation b₀ z (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w)))⟫_ℂ‖ ≤
        4 * Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
          ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v)‖ *
          ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w)‖ := by
  let κ := finiteSqueezingExponentialRadius β T m
  have hκ : 0 < κ := finiteSqueezingExponentialRadius_pos hβ hT m
  have hr : |Real.exp (-κ)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ)
  obtain ⟨c, hc, hkernel⟩ := pekarRelativeWeyl_translated_gaussian_bound b₀ (Real.exp (-κ)) hr
  refine ⟨c, hc, ?_⟩
  intro M q K b d hd1 hd hgap htrace x hm v w α P y z
  obtain ⟨zv, hzv, hnv⟩ := finiteSqueezedTrialMap_exists_damping_preimage
    b d hd1 hβ hd hgap htrace x m hm v
  obtain ⟨zw, hzw, hnw⟩ := finiteSqueezedTrialMap_exists_damping_preimage
    b d hd1 hβ hd hgap htrace x m hm w
  have h := hkernel α P y z zv zw
  change numberDamping (Real.exp (-κ)) _ zv = _ at hzv
  change numberDamping (Real.exp (-κ)) _ zw = _ at hzw
  rw [hzv, hzw] at h
  have hn := mul_le_mul hnv hnw (norm_nonneg zw) (by positivity)
  calc
    _ ≤ Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * ‖zv‖ * ‖zw‖ := h
    _ = Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * (‖zv‖ * ‖zw‖) := by ring
    _ ≤ Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
        ((2 * ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x v)‖) *
          (2 * ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd1 x w)‖)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = _ := by ring

end Spatial
