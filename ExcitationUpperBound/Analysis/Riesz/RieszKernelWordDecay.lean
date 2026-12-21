import ExcitationUpperBound.Analysis.Riesz.RieszKernelWordHomogeneity
noncomputable section
open Set
namespace Spatial.Analysis

/-- ALL ordinary kernel derivatives have the source order of homogeneity.
The constant is derived from the actual derivative on the compact unit sphere. -/
theorem rieszKernelOne_word_decay (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, x ≠ 0 →
      |coordinateWordDerivative w rieszKernelOne x| ≤ C/‖x‖^(2+w.length) := by
  have hc : ContinuousOn (coordinateWordDerivative w rieszKernelOne)
      (Metric.sphere (0 : Spatial.EuclideanSpace3) 1) := by
    apply (rieszKernelOne_word_contDiffOn_punctured w).continuousOn.mono
    intro z hz
    have hn : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact hne
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Spatial.EuclideanSpace3) (1:ℝ)).exists_bound_of_continuousOn hc
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x hx
  let r : ℝ := ‖x‖
  let u : Spatial.EuclideanSpace3 := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hu : ‖u‖=1 := by
    change ‖‖x‖⁻¹ • x‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hru : r • u=x := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hh := rieszKernelOne_word_homogeneous w r hr u hu0
  rw [hru] at hh
  have hb : |coordinateWordDerivative w rieszKernelOne u| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB u (by simpa only [Metric.mem_sphere,dist_zero_right] using hu)
  apply (le_div_iff₀ (pow_pos hr (2+w.length))).mpr
  calc
    |coordinateWordDerivative w rieszKernelOne x| * r^(2+w.length) =
        |r^(2+w.length)*coordinateWordDerivative w rieszKernelOne x| := by
          rw [abs_mul,abs_of_pos (pow_pos hr _)]; ring
    _ = |coordinateWordDerivative w rieszKernelOne u| := congrArg abs hh
    _ ≤ B := hb
    _ ≤ max 0 B := le_max_right _ _

end Spatial.Analysis
