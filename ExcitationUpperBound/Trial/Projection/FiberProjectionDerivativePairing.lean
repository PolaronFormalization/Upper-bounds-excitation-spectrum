import ExcitationUpperBound.Trial.Projection.FiberProjectionContinuity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integration by parts after the physical fiber projection

Strong Bochner L¹ electron derivatives suffice. Translation covariance
and the original Fock unitaries give integration by parts directly,
without a separate smooth-core approximation or an extra momentum domain.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open Bosons
open scoped InnerProductSpace

variable {J : Type*}

/-- Both projected electron translations have constant mutual inner product. -/
theorem fiberTrialProjectionL1_translated_inner
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : IntegrableElectronPhononSpace) :
    ⟪fiberTrialProjectionL1 b P g (electronTranslationL1 y F),
      fiberTrialProjectionL1 b P g (electronTranslationL1 y G)⟫_ℂ =
      ⟪fiberTrialProjectionL1 b P g F, fiberTrialProjectionL1 b P g G⟫_ℂ := by
  rw [← fiberTrialProjectionL1_translation, ← fiberTrialProjectionL1_translation]
  exact fiberTranslation_inner b P (-y) _ _

/-- The electron translation generator is skew in the projected pairing. -/
theorem fiberTrialProjectionL1_derivative_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G D E : IntegrableElectronPhononSpace) (j : Fin 3)
    (hF : HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) F) D 0)
    (hG : HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) G) E 0) :
    ⟪fiberTrialProjectionL1 b P g F, fiberTrialProjectionL1 b P g E⟫_ℂ =
      -⟪fiberTrialProjectionL1 b P g D, fiberTrialProjectionL1 b P g G⟫_ℂ := by
  let S := fiberTrialProjectionL1 b P g
  have hSF : HasDerivAt (fun t : ℝ =>
      S (electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) F)) (S D) 0 :=
    (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hF
  have hSG : HasDerivAt (fun t : ℝ =>
      S (electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) G)) (S E) 0 :=
    (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hG
  have h := hSF.inner ℂ hSG
  simp only [zero_smul, electronTranslationL1_zero] at h
  have he : (fun t : ℝ =>
      ⟪S (electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) F),
        S (electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ)) G)⟫_ℂ) =
      (fun _ : ℝ => ⟪S F, S G⟫_ℂ) :=
    funext (fun t => fiberTrialProjectionL1_translated_inner b P _ g F G)
  rw [he] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) ⟪S F, S G⟫_ℂ)
  exact eq_neg_of_add_eq_zero_left hz

end Spatial
