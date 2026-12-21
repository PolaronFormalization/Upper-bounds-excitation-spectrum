import ExcitationUpperBound.Pekar.PolarizationMinimality
import ExcitationUpperBound.Pekar.PolarizationStrictSign

/-! Strict polarization equality gives pointwise ordering of the same
continuous nonnegative minimizer representative on a normal half-space.
The sign sets are open; their cross rectangle excludes the diagonal. -/
noncomputable section
open Classical
open MeasureTheory Filter Set
namespace Spatial.Analysis

lemma pekarPolarizationInteractionDefect_integral_congr_ae
    (n : Spatial.EuclideanSpace3) (b : ℝ)
    {ρ σ : Spatial.EuclideanSpace3 → ℝ} (he : ρ =ᵐ[volume] σ) :
    (∫ x in affinePositiveHalfSpace n b, ∫ y in affinePositiveHalfSpace n b,
      pekarPolarizationInteractionDefect n b ρ (x, y)) =
      ∫ x in affinePositiveHalfSpace n b, ∫ y in affinePositiveHalfSpace n b,
        pekarPolarizationInteractionDefect n b σ (x, y) := by
  have hr := (measurePreserving_halfSpaceReflection n b).quasiMeasurePreserving.ae he
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := affinePositiveHalfSpace n b) he,
    ae_restrict_of_ae (s := affinePositiveHalfSpace n b) hr] with x hx hxR
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := affinePositiveHalfSpace n b) he,
    ae_restrict_of_ae (s := affinePositiveHalfSpace n b) hr] with y hy hyR
  simp only [pekarPolarizationInteractionDefect, hx, hxR, hy, hyR]

theorem pekar_real_minimizer_normal_ordering
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (ψ : Spatial.EuclideanSpace3 → ℝ) (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x)
    (hrep : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x => (ψ x : ℂ)) :
    (∀ x ∈ affinePositiveHalfSpace n 0, ψ (normalReflection n x) ≤ ψ x) ∨
      (∀ x ∈ affinePositiveHalfSpace n 0, ψ x ≤ ψ (normalReflection n x)) := by
  let H := affinePositiveHalfSpace n 0
  let ρ : Spatial.EuclideanSpace3 → ℝ := fun x => ψ x ^ 2
  let s := halfSpaceReflection n 0
  let d : Spatial.EuclideanSpace3 → ℝ := fun x => ρ x - ρ (s x)
  let F := pekarPolarizationInteractionDefect n 0 ρ
  have hs (x : Spatial.EuclideanSpace3) : s x = normalReflection n x := by
    simp only [s, halfSpaceReflection_apply, zero_smul, sub_zero, add_zero]
  have hρeq : sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u) =ᵐ[volume] ρ := by
    filter_upwards [hrep] with x hx
    change ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 = ψ x ^ 2
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re := by
    filter_upwards [hrep] with x hx
    rw [hx, Complex.ofReal_re]
    exact hψpos x
  have hzero : (∫ x in H, ∫ y in H, F (x, y)) = 0 := by
    have hz := pekar_minimizer_normal_polarization_defect_zero n hn u hmass henergy hpos
    rw [pekarPolarizationInteractionDefect_integral_congr_ae n 0 hρeq] at hz
    exact hz
  have h₁ : MemLp ρ 1 volume :=
    (sobolevCoulombDensity_memLp_one (SobolevRealWeakSpace.toComplex u)).ae_eq hρeq
  have h₃ : MemLp ρ 3 volume :=
    (sobolevCoulombDensity_memLp_three (SobolevRealWeakSpace.toComplex u)).ae_eq hρeq
  have hρcont : Continuous ρ := hψ.pow 2
  have hF : IntegrableOn F (H ×ˢ H)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    integrableOn_pekarPolarizationInteractionDefect n hn 0 hρcont.measurable h₁ h₃
  have hproductzero : (∫ q in H ×ˢ H, F q
      ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = 0 := by
    rw [← Measure.prod_restrict]
    have hi : Integrable F ((volume.restrict H).prod (volume.restrict H)) := by
      rw [Measure.prod_restrict]
      exact hF
    rw [integral_prod _ hi]
    exact hzero
  have hd : Continuous d := hρcont.sub (hρcont.comp (halfSpaceReflection n 0).continuous)
  by_cases hplus : ∀ x ∈ H, 0 ≤ d x
  · left
    intro x hx
    have hsq : ψ (normalReflection n x) ^ 2 ≤ ψ x ^ 2 := by
      have he := sub_nonneg.mp (hplus x hx)
      simpa only [ρ, hs] using he
    exact (sq_le_sq₀ (hψpos _) (hψpos _)).mp hsq
  by_cases hminus : ∀ x ∈ H, d x ≤ 0
  · right
    intro x hx
    have hsq : ψ x ^ 2 ≤ ψ (normalReflection n x) ^ 2 := by
      have he := sub_nonpos.mp (hminus x hx)
      simpa only [ρ, hs] using he
    exact (sq_le_sq₀ (hψpos _) (hψpos _)).mp hsq
  push_neg at hplus hminus
  let P : Set Spatial.EuclideanSpace3 := {x | x ∈ H ∧ 0 < d x}
  let N : Set Spatial.EuclideanSpace3 := {x | x ∈ H ∧ d x < 0}
  have hPopen : IsOpen P := by
    change IsOpen (affinePositiveHalfSpace n 0 ∩ {x | (0 : ℝ) < d x})
    exact (isOpen_affinePositiveHalfSpace n 0).inter
      (isOpen_lt (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => (0 : ℝ))) hd)
  have hNopen : IsOpen N := by
    change IsOpen (affinePositiveHalfSpace n 0 ∩ {x | d x < (0 : ℝ)})
    exact (isOpen_affinePositiveHalfSpace n 0).inter
      (isOpen_lt hd (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => (0 : ℝ))))
  have hP : 0 < (volume : Measure Spatial.EuclideanSpace3) P :=
    hPopen.measure_pos volume hminus
  have hN : 0 < (volume : Measure Spatial.EuclideanSpace3) N :=
    hNopen.measure_pos volume hplus
  have hstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < F (x, y) := by
    intro x hx y hy
    have hxy : x ≠ y := by
      intro he
      have ha := hx.2
      have hb := hy.2
      rw [he] at ha
      linarith
    exact mul_pos (halfSpaceReflection_coulomb_kernel_gap_pos n hn 0 hx.1 hy.1 hxy)
      (pekar_polarization_sign_defect_pos hx.2 hy.2)
  have hpositive := pekar_polarization_strict_setIntegral_of_cross_sign F H P N
    (isOpen_affinePositiveHalfSpace n 0).measurableSet hF
    (fun x hx y hy => pekarPolarizationInteractionDefect_nonneg n hn 0 ρ x y hx hy)
    (fun _ hx => hx.1) (fun _ hx => hx.1) hP hN hstrict
  rw [hproductzero] at hpositive
  exact False.elim (lt_irrefl 0 hpositive)

end Spatial.Analysis
