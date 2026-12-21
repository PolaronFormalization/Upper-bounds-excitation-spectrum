import ExcitationUpperBound.Analysis.CoordinateDerivativeCommutation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.OfFn

noncomputable section
open scoped ContDiff

namespace ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ordered word of ordinary real directional derivatives, acting on actual functions. -/
def directionWordDerivative : List E → (E → F) → E → F
  | [], f => f
  | v :: w, f => fun x => fderiv ℝ (directionWordDerivative w f) x v

/-- Applying a finite word consumes precisely its length in differentiability order. -/
lemma directionWordDerivative_contDiff {m : ℕ} {f : E → F} (hf : ContDiff ℝ m f)
    (w : List E) (k : ℕ) (horder : w.length + k ≤ m) :
    ContDiff ℝ k (directionWordDerivative w f) := by
  induction w generalizing k with
  | nil =>
    exact hf.of_le (by exact_mod_cast (by simpa using horder : k ≤ m))
  | cons v w ih =>
    have ht : ContDiff ℝ (k + 1 : ℕ) (directionWordDerivative w f) :=
      ih (k + 1) (by simp only [List.length_cons] at horder; omega)
    have hd : ContDiff ℝ k (fderiv ℝ (directionWordDerivative w f)) :=
      ht.fderiv_right (by simp)
    exact hd.clm_apply contDiff_const

/-- Permuting a word is valid through the stated finite differentiability order.
The adjacent-swap step uses only the `C²` regularity remaining after the tail. -/
lemma directionWordDerivative_perm {m : ℕ} {f : E → F} {w₁ w₂ : List E}
    (hp : w₁.Perm w₂) (hf : ContDiff ℝ m f) (horder : w₁.length ≤ m) :
    directionWordDerivative w₁ f = directionWordDerivative w₂ f := by
  revert horder
  induction hp using List.Perm.recOnSwap' with
  | nil => intro _; rfl
  | @cons v w₁ w₂ hp ih =>
    intro horder
    have he := ih (by simp only [List.length_cons] at horder; omega)
    exact congrArg (fun q : E → F => fun x => fderiv ℝ q x v) he
  | @swap' v w w₁ w₂ hp ih =>
    intro horder
    have he := ih (by simp only [List.length_cons] at horder; omega)
    have ht : ContDiff ℝ 2 (directionWordDerivative w₁ f) :=
      hf.directionWordDerivative_contDiff w₁ 2
        (by simp only [List.length_cons] at horder; omega)
    calc
      directionWordDerivative (w :: v :: w₁) f =
          directionWordDerivative (v :: w :: w₁) f := by
        funext x
        exact (ht.contDiffAt (x := x)).mixed_directional_derivatives_comm v w
      _ = directionWordDerivative (v :: w :: w₂) f := by
        simp only [directionWordDerivative]
        rw [he]
  | @trans w₁ w₂ w₃ hp₁ hp₂ ih₁ ih₂ =>
    intro horder
    exact (ih₁ horder).trans (ih₂ (by simpa only [← hp₁.length_eq] using horder))

end ContDiff

namespace Spatial.Analysis

/-- Coordinate words use the existing Euclidean momentum axes and ordinary real derivatives. -/
def coordinateWordDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin 3)) (f : Spatial.EuclideanSpace3 → F) : Spatial.EuclideanSpace3 → F :=
  ContDiff.directionWordDerivative (w.map momentumAxis) f

lemma coordinateWordDerivative_contDiff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : Spatial.EuclideanSpace3 → F} (hf : ContDiff ℝ m f)
    (w : List (Fin 3)) (k : ℕ) (horder : w.length + k ≤ m) :
    ContDiff ℝ k (coordinateWordDerivative w f) :=
  hf.directionWordDerivative_contDiff _ _ (by simpa using horder)

lemma coordinateWordDerivative_perm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : Spatial.EuclideanSpace3 → F} {w₁ w₂ : List (Fin 3)}
    (hp : w₁.Perm w₂) (hf : ContDiff ℝ m f) (horder : w₁.length ≤ m) :
    coordinateWordDerivative w₁ f = coordinateWordDerivative w₂ f :=
  ContDiff.directionWordDerivative_perm (hp.map momentumAxis) hf (by simpa using horder)

namespace CompactSchwartzTest

/-- The same coordinate word acts on the already constructed compact Schwartz core. -/
def coordinateWordDerivative (w : List (Fin 3)) (f : CompactSchwartzTest) : CompactSchwartzTest :=
  w.foldr coordinateDerivative f

lemma coordinateWordDerivative_coe (w : List (Fin 3)) (f : CompactSchwartzTest) :
    ((coordinateWordDerivative w f).val : Spatial.EuclideanSpace3 → ℂ) =
      Spatial.Analysis.coordinateWordDerivative w f.val := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w f).val x (momentumAxis j)) =
      (fun x => fderiv ℝ (Spatial.Analysis.coordinateWordDerivative w f.val) x (momentumAxis j))
    rw [ih]

lemma coordinateWordDerivative_ofFn {n : ℕ} (j : Fin n → Fin 3) (f : CompactSchwartzTest) :
    coordinateWordDerivative (List.ofFn j) f = iteratedCoordinateDerivative j f := by
  induction n with
  | zero =>
    apply Subtype.ext
    ext x
    rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change coordinateDerivative (j 0) (coordinateWordDerivative (List.ofFn (Fin.tail j)) f) = _
    rw [ih (Fin.tail j)]
    apply Subtype.ext
    rfl

/-- This is the cast-free bridge for the canonical replicated multiindex word. -/
lemma coordinateWordDerivative_eq_iterated (w : List (Fin 3)) (f : CompactSchwartzTest) :
    coordinateWordDerivative w f = iteratedCoordinateDerivative w.get f := by
  simpa only [List.ofFn_get] using coordinateWordDerivative_ofFn w.get f

lemma coordinateWordDerivative_perm {w₁ w₂ : List (Fin 3)} (hp : w₁.Perm w₂)
    (f : CompactSchwartzTest) : coordinateWordDerivative w₁ f = coordinateWordDerivative w₂ f := by
  apply Subtype.ext
  ext x
  have he := Spatial.Analysis.coordinateWordDerivative_perm hp (f.val.smooth w₁.length) (le_refl _)
  exact (congrFun (coordinateWordDerivative_coe w₁ f) x).trans
    ((congrFun he x).trans (congrFun (coordinateWordDerivative_coe w₂ f) x).symm)

end CompactSchwartzTest
end Spatial.Analysis
