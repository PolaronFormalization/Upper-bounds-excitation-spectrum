import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import ExcitationUpperBound.Analysis.DirectionalProductRule

noncomputable section
open Finset
open scoped ContDiff

namespace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A repeated ordinary word is evaluation of the iterated real derivative in that direction. -/
lemma directionWordDerivative_replicate {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ n f) (v : E) :
    directionWordDerivative (List.replicate n v) f =
      fun x => iteratedFDeriv ℝ n f x (fun _ => v) := by
  induction n generalizing f with
  | zero => funext x; rfl
  | succ n ih =>
    have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    change (fun x => fderiv ℝ (directionWordDerivative (List.replicate n v) f) x v) = _
    rw [ih hfn]
    funext x
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.contDiffAt (x := x)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (n + 1) => v)).symm

lemma directionWordDerivative_append (w z : List E) (f : E → F) :
    directionWordDerivative (w ++ z) f = directionWordDerivative w (directionWordDerivative z f) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change (fun x => fderiv ℝ (directionWordDerivative (w ++ z) f) x v) = _
    rw [ih]
    rfl
end ContDiff

namespace Spatial.Analysis

/-- An abbreviation for one constant block in the existing ordinary coordinate-word operator. -/
abbrev coordinateAxisPower (j : Fin 3) (n : ℕ) (f : Spatial.EuclideanSpace3 → ℂ) :=
  coordinateWordDerivative (List.replicate n j) f

lemma coordinateAxisPower_contDiff {m : ℕ} {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ m f) (j : Fin 3) (n k : ℕ) (h : n + k ≤ m) :
    ContDiff ℝ k (coordinateAxisPower j n f) :=
  coordinateWordDerivative_contDiff hf _ _ (by simpa using h)

lemma coordinateAxisPower_eq_iteratedFDeriv {n : ℕ} {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ n f) (j : Fin 3) :
    coordinateAxisPower j n f = fun x => iteratedFDeriv ℝ n f x (fun _ => momentumAxis j) := by
  simpa only [coordinateAxisPower, coordinateWordDerivative, List.map_replicate] using
    hf.directionWordDerivative_replicate (momentumAxis j)

lemma coordinateAxisPower_eq_slice {n : ℕ} {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ n f) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateAxisPower j n f x =
      iteratedDeriv n (fun t : ℝ => f (x + t • momentumAxis j)) 0 := by
  rw [coordinateAxisPower_eq_iteratedFDeriv hf]
  exact hf.iteratedFDeriv_const_direction_eq_iteratedDeriv _ _

lemma coordinateAxisPower_mul (j : Fin 3) (n : ℕ)
    {f g : Spatial.EuclideanSpace3 → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    coordinateAxisPower j n (fun y => f y * g y) = fun x =>
      ∑ i ∈ range (n + 1), (n.choose i : ℂ) *
        (coordinateAxisPower j i f x * coordinateAxisPower j (n - i) g x) := by
  funext x
  rw [coordinateAxisPower_eq_iteratedFDeriv (hf.mul hg)]
  dsimp only
  rw [hf.iteratedFDeriv_const_direction_mul hg x (momentumAxis j)]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hin)
  have hgi : ContDiff ℝ ((n - i : ℕ) : ℕ∞ω) g :=
    hg.of_le (by exact_mod_cast Nat.sub_le n i)
  rw [coordinateAxisPower_eq_iteratedFDeriv hfi, coordinateAxisPower_eq_iteratedFDeriv hgi]
  ring

lemma coordinateAxisPower_const_mul (j : Fin 3) (n : ℕ) (c : ℂ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : ContDiff ℝ n f) :
    coordinateAxisPower j n (fun x => c * f x) = fun x => c * coordinateAxisPower j n f x := by
  funext x
  rw [coordinateAxisPower_eq_slice (contDiff_const.mul hf), coordinateAxisPower_eq_slice hf]
  exact iteratedDeriv_const_mul_field _ _

lemma coordinateAxisPower_sum {ι : Type*} (j : Fin 3) (n : ℕ) (s : Finset ι)
    (f : ι → Spatial.EuclideanSpace3 → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    coordinateAxisPower j n (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, coordinateAxisPower j n (f i) x := by
  classical
  funext x
  rw [coordinateAxisPower_eq_slice (ContDiff.sum hf)]
  have hslices : ∀ i ∈ s,
      ContDiffAt ℝ n (fun t : ℝ => f i (x + t • momentumAxis j)) 0 := by
    intro i hi
    exact ((hf i hi).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
  rw [iteratedDeriv_fun_sum (f := fun i t => f i (x + t • momentumAxis j))
    (I := s) hslices]
  apply Finset.sum_congr rfl
  intro i hi
  exact (coordinateAxisPower_eq_slice (hf i hi) j x).symm

/-- Two successive blocks of derivatives: the bounded binomial box is literal. -/
lemma coordinateAxisPower_two_mul (j l : Fin 3) (a b : ℕ)
    {f g : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ (a + b : ℕ) f) (hg : ContDiff ℝ (a + b : ℕ) g)
    (x : Spatial.EuclideanSpace3) :
    coordinateAxisPower j a (coordinateAxisPower l b (fun y => f y * g y)) x =
      ∑ i ∈ range (a + 1), ∑ k ∈ range (b + 1),
        ((a.choose i : ℂ) * (b.choose k : ℂ)) *
          (coordinateAxisPower j i (coordinateAxisPower l k f) x *
            coordinateAxisPower j (a - i) (coordinateAxisPower l (b - k) g) x) := by
  have hfb : ContDiff ℝ b f := hf.of_le (by exact_mod_cast (by omega : b ≤ a + b))
  have hgb : ContDiff ℝ b g := hg.of_le (by exact_mod_cast (by omega : b ≤ a + b))
  have hfk (k : ℕ) (hk : k ∈ range (b + 1)) :
      ContDiff ℝ a (coordinateAxisPower l k f) :=
    coordinateAxisPower_contDiff hf l k a (by have := mem_range.mp hk; omega)
  have hgk (k : ℕ) (hk : k ∈ range (b + 1)) :
      ContDiff ℝ a (coordinateAxisPower l (b - k) g) :=
    coordinateAxisPower_contDiff hg l (b - k) a (by omega)
  let term (k : ℕ) (y : Spatial.EuclideanSpace3) :=
    (b.choose k : ℂ) * (coordinateAxisPower l k f y * coordinateAxisPower l (b - k) g y)
  have hterm (k : ℕ) (hk : k ∈ range (b + 1)) : ContDiff ℝ a (term k) :=
    contDiff_const.mul ((hfk k hk).mul (hgk k hk))
  rw [coordinateAxisPower_mul l b hfb hgb]
  change coordinateAxisPower j a (fun y => ∑ k ∈ range (b + 1), term k y) x = _
  rw [coordinateAxisPower_sum j a (range (b + 1)) term hterm]
  have he (k : ℕ) (hk : k ∈ range (b + 1)) :
      coordinateAxisPower j a (term k) x =
        ∑ i ∈ range (a + 1), ((a.choose i : ℂ) * (b.choose k : ℂ)) *
          (coordinateAxisPower j i (coordinateAxisPower l k f) x *
            coordinateAxisPower j (a - i) (coordinateAxisPower l (b - k) g) x) := by
    dsimp only [term]
    rw [coordinateAxisPower_const_mul j a _ ((hfk k hk).mul (hgk k hk)),
      coordinateAxisPower_mul j a (hfk k hk) (hgk k hk)]
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ k ∈ range (b + 1), coordinateAxisPower j a (term k) x) =
        ∑ k ∈ range (b + 1), ∑ i ∈ range (a + 1),
          ((a.choose i : ℂ) * (b.choose k : ℂ)) *
            (coordinateAxisPower j i (coordinateAxisPower l k f) x *
              coordinateAxisPower j (a - i) (coordinateAxisPower l (b - k) g) x) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact he k hk
    _ = _ := Finset.sum_comm

/-- The canonical three-block word from the source, on ordinary functions. -/
abbrev coordinateBlockDerivative (a b c : ℕ) (f : Spatial.EuclideanSpace3 → ℂ) :=
  coordinateWordDerivative (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2) f

lemma coordinateBlockDerivative_eq (a b c : ℕ) (f : Spatial.EuclideanSpace3 → ℂ) :
    coordinateBlockDerivative a b c f =
      coordinateAxisPower 0 a (coordinateAxisPower 1 b (coordinateAxisPower 2 c f)) := by
  simp only [coordinateBlockDerivative, coordinateAxisPower, coordinateWordDerivative,
    List.map_append, ContDiff.directionWordDerivative_append]

/-- Full three-axis Leibniz formula in the exact bounded multiindex box. Only `C^(a+b+c)`
is assumed; no derivative permutation or analyticity is used in this product expansion. -/
theorem coordinateBlockDerivative_mul (a b c : ℕ)
    {f g : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ (a + b + c : ℕ) f) (hg : ContDiff ℝ (a + b + c : ℕ) g)
    (x : Spatial.EuclideanSpace3) :
    coordinateBlockDerivative a b c (fun y => f y * g y) x =
      ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1),
        ((a.choose i : ℂ) * (b.choose j : ℂ) * (c.choose k : ℂ)) *
          (coordinateBlockDerivative i j k f x *
            coordinateBlockDerivative (a - i) (b - j) (c - k) g x) := by
  have hfbc : ContDiff ℝ (b + c : ℕ) f := hf.of_le (by exact_mod_cast (by omega : b + c ≤ a + b + c))
  have hgbc : ContDiff ℝ (b + c : ℕ) g := hg.of_le (by exact_mod_cast (by omega : b + c ≤ a + b + c))
  let F (j k : ℕ) := coordinateAxisPower 1 j (coordinateAxisPower 2 k f)
  let G (j k : ℕ) := coordinateAxisPower 1 (b - j) (coordinateAxisPower 2 (c - k) g)
  have hF (j k : ℕ) (hj : j ∈ range (b + 1)) (hk : k ∈ range (c + 1)) :
      ContDiff ℝ a (F j k) := by
    have ht : ContDiff ℝ (a + b : ℕ) (coordinateAxisPower 2 k f) :=
      coordinateAxisPower_contDiff hf 2 k (a + b) (by have := mem_range.mp hk; omega)
    exact coordinateAxisPower_contDiff ht 1 j a (by have := mem_range.mp hj; omega)
  have hG (j k : ℕ) (_hj : j ∈ range (b + 1)) (_hk : k ∈ range (c + 1)) :
      ContDiff ℝ a (G j k) := by
    have ht : ContDiff ℝ (a + b : ℕ) (coordinateAxisPower 2 (c - k) g) :=
      coordinateAxisPower_contDiff hg 2 (c - k) (a + b) (by omega)
    exact coordinateAxisPower_contDiff ht 1 (b - j) a (by omega)
  let term (j k : ℕ) (y : Spatial.EuclideanSpace3) :=
    ((b.choose j : ℂ) * (c.choose k : ℂ)) * (F j k y * G j k y)
  have hterm (j k : ℕ) (hj : j ∈ range (b + 1)) (hk : k ∈ range (c + 1)) :
      ContDiff ℝ a (term j k) :=
    contDiff_const.mul ((hF j k hj hk).mul (hG j k hj hk))
  let out (i j k : ℕ) :=
    ((a.choose i : ℂ) * (b.choose j : ℂ) * (c.choose k : ℂ)) *
      (coordinateAxisPower 0 i (F j k) x * coordinateAxisPower 0 (a - i) (G j k) x)
  have hinner : coordinateAxisPower 1 b (coordinateAxisPower 2 c (fun y => f y * g y)) =
      fun y => ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), term j k y := by
    funext y
    exact coordinateAxisPower_two_mul 1 2 b c hfbc hgbc y
  have hsum (j : ℕ) (hj : j ∈ range (b + 1)) :
      ContDiff ℝ a (fun y => ∑ k ∈ range (c + 1), term j k y) :=
    ContDiff.sum (fun k hk => hterm j k hj hk)
  have hexpand (j : ℕ) (hj : j ∈ range (b + 1)) :
      coordinateAxisPower 0 a (fun y => ∑ k ∈ range (c + 1), term j k y) x =
        ∑ k ∈ range (c + 1), ∑ i ∈ range (a + 1), out i j k := by
    rw [coordinateAxisPower_sum 0 a (range (c + 1)) (term j) (fun k hk => hterm j k hj hk)]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [term]
    rw [coordinateAxisPower_const_mul 0 a _ ((hF j k hj hk).mul (hG j k hj hk)),
      coordinateAxisPower_mul 0 a (hF j k hj hk) (hG j k hj hk)]
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [out]
    ring
  simp only [coordinateBlockDerivative_eq]
  rw [hinner, coordinateAxisPower_sum 0 a (range (b + 1))
    (fun j y => ∑ k ∈ range (c + 1), term j k y) hsum]
  change (∑ j ∈ range (b + 1),
    coordinateAxisPower 0 a (fun y => ∑ k ∈ range (c + 1), term j k y) x) =
      ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), out i j k
  calc
    _ = ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), ∑ i ∈ range (a + 1), out i j k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hexpand j hj
    _ = ∑ j ∈ range (b + 1), ∑ i ∈ range (a + 1), ∑ k ∈ range (c + 1), out i j k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end Spatial.Analysis
