import ExcitationUpperBound.Analysis.MeasurableKernelSections
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The finite-family kernel estimate used by the Hessian construction.
Bessel is applied to the conjugated row, since the complex inner product is
linear in its second argument. No Hilbert--Schmidt carrier is introduced. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

local notation "E" => Spatial.EuclideanSpace3

private lemma kernel_row_finite_bessel {m : ℕ} (f : Fin m → Spatial.OnePhonon)
    (hf : Orthonormal ℂ f) {l : E → ℂ} (hl : MemLp l 2 volume) :
    (∑ j, ‖∫ q, l q * f j q‖ ^ 2) ≤ ∫ q, ‖l q‖ ^ 2 := by
  let r : Spatial.OnePhonon := hl.star.toLp (fun q => star (l q))
  have hr : r =ᵐ[volume] (fun q => star (l q)) := hl.star.coeFn_toLp
  have he (j : Fin m) : inner ℂ r (f j) = ∫ q, l q * f j q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [hq, RCLike.inner_apply']
    change star (star (l q)) * f j q = l q * f j q
    rw [star_star]
  have hn : ‖r‖ ^ 2 = ∫ q, ‖l q‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [hq, norm_star]
  have hb := hf.sum_inner_products_le r (s := Finset.univ)
  have hsymm (j : Fin m) : ‖inner ℂ (f j) r‖ = ‖inner ℂ r (f j)‖ :=
    norm_inner_symm (f j) r
  simp_rw [hsymm, he] at hb
  rw [hn] at hb
  exact hb

/-- The pointwise finite Bessel bound holds on genuine square-integrable rows. -/
lemma kernelSection_finiteFamily_bound_ae {m : ℕ}
    (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
    (f : Fin m → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    ∀ᵐ p ∂(volume : Measure E),
      (∑ j, ‖kernelSection L (f j) p‖ ^ 2) ≤ ∫ q, ‖L (p, q)‖ ^ 2 := by
  filter_upwards [kernel_rows_memLp L] with p hp
  exact kernel_row_finite_bessel f hf hp

/-- The exact finite-family estimate for the actual bounded kernel operator. -/
theorem kernelSectionOperator_finiteFamily_bound {m : ℕ}
    (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
    (f : Fin m → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑ j, ‖kernelSectionOperator L (f j)‖ ^ 2) ≤ ‖L‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  have hout (j : Fin m) : Integrable
      (fun p => ‖kernelSectionOperator L (f j) p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (kernelSectionOperator L (f j)))).mp (Lp.memLp _)
  have he : (∑ j, ‖kernelSectionOperator L (f j)‖ ^ 2) =
      ∫ p, ∑ j, ‖kernelSectionOperator L (f j) p‖ ^ 2 := by
    simp_rw [l2_norm_sq (𝕜 := ℂ)]
    exact (integral_finsetSum Finset.univ (fun j _ => hout j)).symm
  rw [he]
  calc
    _ ≤ ∫ p, ∫ q, ‖L (p, q)‖ ^ 2 := by
      apply integral_mono_ae (integrable_finsetSum Finset.univ (fun j _ => hout j))
        hi.integral_prod_left
      have ha : ∀ᵐ p ∂(volume : Measure E), ∀ j : Fin m,
          kernelSectionOperator L (f j) p = kernelSection L (f j) p :=
        ae_all_iff.mpr fun j => kernelSectionOperator_ae L (f j)
      filter_upwards [ha, kernelSection_finiteFamily_bound_ae L f hf] with p hp hb
      simpa only [hp] using hb
    _ = ∫ z, ‖L z‖ ^ 2 ∂((volume : Measure E).prod (volume : Measure E)) :=
      (integral_prod _ hi).symm
    _ = ‖L‖ ^ 2 := (l2_norm_sq (𝕜 := ℂ) L).symm

theorem kernelSectionOperator_finiteFamily_bound_integral {m : ℕ}
    (L : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))
    (f : Fin m → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑ j, ‖kernelSectionOperator L (f j)‖ ^ 2) ≤ ∫ p, ∫ q, ‖L (p, q)‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  rw [← integral_prod _ hi, ← l2_norm_sq (𝕜 := ℂ) L]
  exact kernelSectionOperator_finiteFamily_bound L f hf

end Spatial.Analysis
