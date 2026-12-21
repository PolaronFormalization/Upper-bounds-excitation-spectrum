import ExcitationUpperBound.Trial.Momentum.MomentumDressing
import ExcitationUpperBound.Trial.Translation.RelativeWeylTranslation
import Mathlib.Tactic.Ring

/-!
# The exact Pekar relative phase and residual field

These are the literal scalar product and field difference used in the
trial projection. The phase is not defined through its Taylor expansion.
The positive field translation is `oneBosonTranslation (-y)`.
-/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace

/-- The residual Weyl smearing `(I-Ty) φP`. -/
def pekarRelativeField (α : ℝ) (P y : Spatial.EuclideanSpace3) : OnePhonon :=
  momentumDressedPekarField α P -
    oneBosonTranslation y (momentumDressedPekarField α P)

/-- The exact real phase of the momentum-dependent relative Weyl kernel. -/
def pekarRelativePhase (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℝ :=
  -⟪P, y⟫_ℝ + α ^ 2 *
    (⟪momentumDressedPekarField α P,
      oneBosonTranslation (-y) (momentumDressedPekarField α P)⟫_ℂ).im

@[simp] theorem pekarRelativeField_zero (α : ℝ) (P : Spatial.EuclideanSpace3) :
    pekarRelativeField α P 0 = 0 := by
  simp only [pekarRelativeField, oneBosonTranslation_apply, lpTranslation_zero, sub_self]

@[simp] theorem pekarRelativePhase_zero (α : ℝ) (P : Spatial.EuclideanSpace3) :
    pekarRelativePhase α P 0 = 0 := by
  simp only [pekarRelativePhase, inner_zero_right, neg_zero, oneBosonTranslation_apply,
    lpTranslation_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_im, mul_zero, zero_add]

/-- Inverting the translation conjugates its diagonal pairing. -/
theorem translation_pairing_im_neg (f : OnePhonon) (y : Spatial.EuclideanSpace3) :
    (⟪f, oneBosonTranslation y f⟫_ℂ).im =
      -(⟪f, oneBosonTranslation (-y) f⟫_ℂ).im := by
  have h := (oneBosonTranslation (-y)).inner_map_map f (oneBosonTranslation y f)
  simp only [oneBosonTranslation_apply, lpTranslation_neg_left] at h
  simp only [oneBosonTranslation_apply]
  rw [← h]
  exact inner_im_symm (𝕜 := ℂ) (lpTranslation 2 (-y) f) f

/-- The exact phase is odd in the relative translation. -/
theorem pekarRelativePhase_neg (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    pekarRelativePhase α P (-y) = -pekarRelativePhase α P y := by
  simp only [pekarRelativePhase, neg_neg, inner_neg_right,
    translation_pairing_im_neg (momentumDressedPekarField α P) y]
  ring

/-- Rescaling the one-phonon field yields precisely the squared coupling
in the exact imaginary scalar product. -/
theorem pekarCoherentDisplacement_translation_pairing_im
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (⟪pekarCoherentDisplacement α P,
      oneBosonTranslation (-y) (pekarCoherentDisplacement α P)⟫_ℂ).im =
      α ^ 2 * (⟪momentumDressedPekarField α P,
        oneBosonTranslation (-y) (momentumDressedPekarField α P)⟫_ℂ).im := by
  simp only [pekarCoherentDisplacement, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  ring

/-- Exact physical relative-translation identity for the chosen momentum
dressing, with its literal residual smearing and scalar phase. -/
theorem pekar_relative_weyl_translation {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.BosonicFockSpace) :
    (Spatial.Bosons.weylUnitary (pekarCoherentDisplacement α P)).symm
      (Complex.exp (-Complex.I * (⟪P, y⟫_ℝ : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary (pekarCoherentDisplacement α P) u)) =
      Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
        fockTranslation b (-y) (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) u) := by
  have h := weyl_conjugated_translation b (pekarCoherentDisplacement α P) P y u
  rw [pekarCoherentDisplacement_translation_pairing_im] at h
  have hfield : pekarCoherentDisplacement α P -
      oneBosonTranslation y (pekarCoherentDisplacement α P) =
      (α : ℂ) • pekarRelativeField α P y := by
    rw [pekarCoherentDisplacement, map_smul, pekarRelativeField, smul_sub]
  rw [hfield] at h
  exact h

end Spatial
