import ExcitationUpperBound.Analysis.Sobolev.SobolevPositivePart

/-! Max/min on the existing real H¹ graph, with exact AE gradient selection
and the pointwise lattice energy identity. No additional analytic profile or
contact-set hypothesis is used. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- Actual maximum, formed within the original real graph. -/
def sobolevMax (f g : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  g + sobolevPositivePart (f - g)

/-- Actual minimum, formed within the original real graph. -/
def sobolevMin (f g : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  f - sobolevPositivePart (f - g)

private lemma max_from_positive (r s : ℝ) : s + max (r - s) 0 = max r s := by
  by_cases h : r ≤ s
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, add_zero]
  · have hs : s ≤ r := (lt_of_not_ge h).le
    rw [max_eq_left (sub_nonneg.mpr hs), max_eq_left hs]
    ring

private lemma min_from_positive (r s : ℝ) : r - max (r - s) 0 = min r s := by
  by_cases h : r ≤ s
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · have hs : s ≤ r := (lt_of_not_ge h).le
    rw [max_eq_left (sub_nonneg.mpr hs), min_eq_right hs]
    ring

lemma sobolevMax_zeroth_ae (f g : SobolevRealWeakSpace 1) :
    (sobolevMax f g).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((max (f.val (SobolevMultiIndex.zero 1) x).re
        (g.val (SobolevMultiIndex.zero 1) x).re : ℝ) : ℂ)) := by
  have hsum := Lp.coeFn_add (g.val (SobolevMultiIndex.zero 1))
    ((sobolevPositivePart (f - g)).val (SobolevMultiIndex.zero 1))
  have hsub := Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1)) (g.val (SobolevMultiIndex.zero 1))
  filter_upwards [hsum, hsub, sobolevPositivePart_zeroth_ae (f - g),
    SobolevRealWeakSpace.coordinate_ae_real g (SobolevMultiIndex.zero 1)] with x hs hd hp hg
  simp only [Pi.add_apply, Pi.sub_apply] at hs hd
  change (g.val (SobolevMultiIndex.zero 1) +
    (sobolevPositivePart (f - g)).val (SobolevMultiIndex.zero 1)) x = _
  change (f - g).val (SobolevMultiIndex.zero 1) x = _ at hd
  rw [hd, Complex.sub_re] at hp
  rw [hs, hp]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re]
    exact max_from_positive _ _
  · simp only [Complex.add_im, Complex.ofReal_im, hg, add_zero]

lemma sobolevMin_zeroth_ae (f g : SobolevRealWeakSpace 1) :
    (sobolevMin f g).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((min (f.val (SobolevMultiIndex.zero 1) x).re
        (g.val (SobolevMultiIndex.zero 1) x).re : ℝ) : ℂ)) := by
  have hdiff := Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1))
    ((sobolevPositivePart (f - g)).val (SobolevMultiIndex.zero 1))
  have hsub := Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1)) (g.val (SobolevMultiIndex.zero 1))
  filter_upwards [hdiff, hsub, sobolevPositivePart_zeroth_ae (f - g),
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)] with x hs hd hp hf
  simp only [Pi.sub_apply] at hs hd
  change (f.val (SobolevMultiIndex.zero 1) -
    (sobolevPositivePart (f - g)).val (SobolevMultiIndex.zero 1)) x = _
  change (f - g).val (SobolevMultiIndex.zero 1) x = _ at hd
  rw [hd, Complex.sub_re] at hp
  rw [hs, hp]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re]
    exact min_from_positive _ _
  · simp only [Complex.sub_im, Complex.ofReal_im, hf, sub_zero]

/-- On the contact set this convention selects Dg; the accepted positive-part
zero-set formula guarantees the actual weak equality there. -/
lemma sobolevMax_first_ae (f g : SobolevRealWeakSpace 1) (j : Fin 3) :
    (sobolevMax f g).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => if (g.val (SobolevMultiIndex.zero 1) x).re < (f.val (SobolevMultiIndex.zero 1) x).re
        then f.val (sobolevFirstIndex j) x else g.val (sobolevFirstIndex j) x) := by
  have hsum := Lp.coeFn_add (g.val (sobolevFirstIndex j))
    ((sobolevPositivePart (f - g)).val (sobolevFirstIndex j))
  have hsub := Lp.coeFn_sub (f.val (sobolevFirstIndex j)) (g.val (sobolevFirstIndex j))
  have hzero := Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1)) (g.val (SobolevMultiIndex.zero 1))
  filter_upwards [hsum, hsub, hzero, sobolevPositivePart_first_ae (f - g) j] with x hs hd hz hp
  simp only [Pi.add_apply, Pi.sub_apply] at hs hd hz
  change (g.val (sobolevFirstIndex j) + (sobolevPositivePart (f - g)).val (sobolevFirstIndex j)) x = _
  change (f - g).val (sobolevFirstIndex j) x = _ at hd
  change (f - g).val (SobolevMultiIndex.zero 1) x = _ at hz
  rw [hz, Complex.sub_re, hd] at hp
  simp only [sub_pos] at hp
  rw [hs, hp]
  split_ifs <;> abel

lemma sobolevMin_first_ae (f g : SobolevRealWeakSpace 1) (j : Fin 3) :
    (sobolevMin f g).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => if (g.val (SobolevMultiIndex.zero 1) x).re < (f.val (SobolevMultiIndex.zero 1) x).re
        then g.val (sobolevFirstIndex j) x else f.val (sobolevFirstIndex j) x) := by
  have hdiff := Lp.coeFn_sub (f.val (sobolevFirstIndex j))
    ((sobolevPositivePart (f - g)).val (sobolevFirstIndex j))
  have hsub := Lp.coeFn_sub (f.val (sobolevFirstIndex j)) (g.val (sobolevFirstIndex j))
  have hzero := Lp.coeFn_sub (f.val (SobolevMultiIndex.zero 1)) (g.val (SobolevMultiIndex.zero 1))
  filter_upwards [hdiff, hsub, hzero, sobolevPositivePart_first_ae (f - g) j] with x hs hd hz hp
  simp only [Pi.sub_apply] at hs hd hz
  change (f.val (sobolevFirstIndex j) - (sobolevPositivePart (f - g)).val (sobolevFirstIndex j)) x = _
  change (f - g).val (sobolevFirstIndex j) x = _ at hd
  change (f - g).val (SobolevMultiIndex.zero 1) x = _ at hz
  rw [hz, Complex.sub_re, hd] at hp
  simp only [sub_pos] at hp
  rw [hs, hp]
  split_ifs <;> abel

/-- The exact source pointwise lattice gradient-energy identity. -/
theorem sobolevMaxMin_gradient_energy_ae (f g : SobolevRealWeakSpace 1) :
    ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      (∑ j : Fin 3, ‖(sobolevMax f g).val (sobolevFirstIndex j) x‖^2) +
        (∑ j : Fin 3, ‖(sobolevMin f g).val (sobolevFirstIndex j) x‖^2) =
      (∑ j : Fin 3, ‖f.val (sobolevFirstIndex j) x‖^2) +
        (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖^2) := by
  have hall : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ∀ j : Fin 3,
      (sobolevMax f g).val (sobolevFirstIndex j) x =
        (if (g.val (SobolevMultiIndex.zero 1) x).re < (f.val (SobolevMultiIndex.zero 1) x).re
          then f.val (sobolevFirstIndex j) x else g.val (sobolevFirstIndex j) x) ∧
      (sobolevMin f g).val (sobolevFirstIndex j) x =
        (if (g.val (SobolevMultiIndex.zero 1) x).re < (f.val (SobolevMultiIndex.zero 1) x).re
          then g.val (sobolevFirstIndex j) x else f.val (sobolevFirstIndex j) x) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [sobolevMax_first_ae f g j, sobolevMin_first_ae f g j] with x hx hy
    exact ⟨hx, hy⟩
  filter_upwards [hall] with x hx
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hx j).1, (hx j).2]
  split_ifs <;> ring

end Spatial.Analysis
