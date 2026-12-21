import ExcitationUpperBound.Analysis.Translation.MomentumCubeRetained
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The actual weighted L² cell vectors used by the finite momentum projection.
Zero-norm cells are deliberately excluded from normalization hypotheses. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma measurableSet_momentumCube (h : ℝ) (a : Fin 3 → ℤ) :
    MeasurableSet (momentumCubeCell h a) :=
  measurableSet_halfOpenCoordinateCube _ _

lemma momentumCube_pairwise_disjoint (h : ℝ) (hh : 0 < h) :
    Pairwise (fun a b : Fin 3 → ℤ => Disjoint (momentumCubeCell h a) (momentumCubeCell h b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro k ha hb
  apply hab
  funext j
  have hfloor (c : Fin 3 → ℤ) (hc : k ∈ momentumCubeCell h c) :
      ⌊k j / h⌋ = c j := by
    change ∀ i, k i ∈ Ico (h * (c i : ℝ)) (h * (c i : ℝ) + h) at hc
    apply Int.floor_eq_on_Ico
    constructor
    · apply (le_div_iff₀ hh).2
      nlinarith [(hc j).1]
    · apply (div_lt_iff₀ hh).2
      nlinarith [(hc j).2]
  exact (hfloor a ha).symm.trans (hfloor b hb)

/-- The cutoff already includes the ball indicator, so restricting to the
half-open cell gives exactly v-hat times 1_(cell ∩ cutoff ball). -/
def momentumCubeWeight (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  ((SpatialInteraction.Model.cutoff_memLp 1 Λ (by norm_num) hΛ).indicator
    (measurableSet_momentumCube h a).nullMeasurableSet).toLp _

lemma momentumCubeWeight_ae (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) :
    momentumCubeWeight Λ h hΛ a =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      (momentumCubeCell h a).indicator (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Source n_C, taken in the original one-phonon L² space. -/
def momentumCubeWeightNorm (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) : ℝ :=
  ‖momentumCubeWeight Λ h hΛ a‖

lemma momentumCubeWeightNorm_sq (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) :
    momentumCubeWeightNorm Λ h hΛ a ^ 2 =
      ∫ k in momentumCubeCell h a, ‖(SpatialInteraction.Model.cutoff 1 Λ k : ℂ)‖ ^ 2 := by
  rw [momentumCubeWeightNorm, l2_norm_sq (𝕜 := ℂ)]
  rw [← integral_indicator (measurableSet_momentumCube h a)]
  apply integral_congr_ae
  filter_upwards [momentumCubeWeight_ae Λ h hΛ a] with k hk
  rw [hk]
  by_cases ha : k ∈ momentumCubeCell h a
  · simp only [indicator_of_mem ha]
  · simp only [indicator_of_notMem ha, norm_zero, zero_pow (by decide : 2 ≠ 0)]

lemma momentumCubeWeight_inner_eq_zero (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (a b : Fin 3 → ℤ) (hab : a ≠ b) :
    ⟪momentumCubeWeight Λ h hΛ a, momentumCubeWeight Λ h hΛ b⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [momentumCubeWeight_ae Λ h hΛ a, momentumCubeWeight_ae Λ h hΛ b] with k ha hb
  rw [ha, hb]
  have hd := momentumCube_pairwise_disjoint h hh hab
  by_cases hka : k ∈ momentumCubeCell h a
  · have hkb : k ∉ momentumCubeCell h b := fun hkb => Set.disjoint_left.mp hd hka hkb
    simp only [indicator_of_notMem hkb, inner_zero_right, Pi.zero_apply]
  · simp only [indicator_of_notMem hka, inner_zero_left, Pi.zero_apply]

/-- The unphased normalized weighted cell vector; zero norms are omitted. -/
def momentumCubeUnitWeight (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  (momentumCubeWeightNorm Λ h hΛ a)⁻¹ • momentumCubeWeight Λ h hΛ a

lemma momentumCubeUnitWeight_norm (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ)
    (ha : momentumCubeWeightNorm Λ h hΛ a ≠ 0) :
    ‖momentumCubeUnitWeight Λ h hΛ a‖ = 1 := by
  rw [momentumCubeUnitWeight, norm_smul, Real.norm_eq_abs]
  have hn : 0 ≤ momentumCubeWeightNorm Λ h hΛ a := norm_nonneg _
  rw [abs_of_nonneg (inv_nonneg.mpr hn)]
  change (momentumCubeWeightNorm Λ h hΛ a)⁻¹ * momentumCubeWeightNorm Λ h hΛ a = 1
  exact inv_mul_cancel₀ ha

end Spatial.Analysis
