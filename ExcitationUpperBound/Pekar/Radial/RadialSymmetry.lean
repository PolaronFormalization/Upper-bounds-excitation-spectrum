import ExcitationUpperBound.Pekar.Radial.Radiality

/-! Equal-radius reflection geometry, full radial symmetry, centered
orthogonal invariance, and uniqueness of the literal barycenter. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma exists_centered_reflection_of_equal_radius
    (m x y : Spatial.EuclideanSpace3) (hxy : x ≠ y) (hr : ‖x - m‖ = ‖y - m‖) :
    ∃ n : Spatial.EuclideanSpace3, ‖n‖ = 1 ∧
      halfSpaceReflection n ⟪n, m⟫_ℝ x = y := by
  let v := x - y
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  let n : Spatial.EuclideanSpace3 := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos]
    exact inv_mul_cancel₀ hvne
  have hvect : v = (x - m) - (y - m) := by dsimp only [v]; abel
  have hi : 2 * ⟪x - m, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [hvect, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real (x - m) (y - m), hr]
    ring
  have hcoef : 2 * (⟪n, x⟫_ℝ - ⟪n, m⟫_ℝ) * ‖v‖⁻¹ = 1 := by
    rw [← inner_sub_right]
    change 2 * ⟪‖v‖⁻¹ • v, x - m⟫_ℝ * ‖v‖⁻¹ = 1
    have hcomm : ⟪v, x - m⟫_ℝ = ⟪x - m, v⟫_ℝ := real_inner_comm (x - m) v
    rw [real_inner_smul_left, hcomm]
    calc
      2 * (‖v‖⁻¹ * ⟪x - m, v⟫_ℝ) * ‖v‖⁻¹ =
          (2 * ⟪x - m, v⟫_ℝ) / ‖v‖ ^ 2 := by
        field_simp [hvne]
        <;> ring
      _ = 1 := by rw [hi, div_self (pow_ne_zero 2 hvne)]
  refine ⟨n, hn, ?_⟩
  rw [halfSpaceReflection_apply_of_unit n hn]
  change x - (2 * (⟪n, x⟫_ℝ - ⟪n, m⟫_ℝ)) • (‖v‖⁻¹ • v) = y
  rw [smul_smul, hcoef, one_smul]
  dsimp only [v]
  abel

/-- The same ordinary minimizer representative is radial about its literal
finite Bochner barycenter. -/
theorem pekarMinimizerRepresentative_radial (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x y : Spatial.EuclideanSpace3)
    (hr : ‖x - pekarMinimizerBarycenter u‖ = ‖y - pekarMinimizerBarycenter u‖) :
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) y := by
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨n, hn, he⟩ := exists_centered_reflection_of_equal_radius
    (pekarMinimizerBarycenter u) x y hxy hr
  have hs := pekarMinimizerRepresentative_barycenter_reflection u hmass henergy hpos n hn x
  rw [he] at hs
  exact hs.symm

theorem pekarMinimizerRepresentative_centered_orthogonal
    (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) :
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
      (U x + pekarMinimizerBarycenter u) =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
        (x + pekarMinimizerBarycenter u) := by
  apply pekarMinimizerRepresentative_radial u hmass henergy hpos
  simp only [add_sub_cancel_right, U.norm_map]

/-- Every radial center of this normalized density equals its barycenter.
Inversion about that center preserves volume and forces the vector mean. -/
theorem pekarMinimizerRepresentative_radial_center_unique
    (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (c : Spatial.EuclideanSpace3)
    (hrad : ∀ x y : Spatial.EuclideanSpace3, ‖x - c‖ = ‖y - c‖ →
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x =
        pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) y) :
    c = pekarMinimizerBarycenter u := by
  let ρ := pekarMinimizerDensityRepresentative u
  let m := pekarMinimizerBarycenter u
  let v : Spatial.EuclideanSpace3 := (2 : ℝ) • c
  have hρinv (x : Spatial.EuclideanSpace3) : ρ (v - x) = ρ x := by
    have hvec : v - x - c = -(x - c) := by dsimp only [v]; module
    have hn : ‖v - x - c‖ = ‖x - c‖ := by rw [hvec, norm_neg]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hrad (v - x) x hn)
  have hv := integrable_pekarMinimizer_first_moment u hmass henergy hpos
  have hρ := pekarMinimizerDensityRepresentative_integrable u hmass henergy hpos
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left v).integral_comp
    (Homeomorph.subLeft v).measurableEmbedding (fun x => ρ x • x)
  change (∫ x, ρ (v - x) • (v - x)) = m at he
  have hfun : (fun x : Spatial.EuclideanSpace3 => ρ (v - x) • (v - x)) =
      fun x => ρ x • v - ρ x • x := by
    funext x
    rw [hρinv, smul_sub]
  have hconst : Integrable (fun x => ρ x • v) volume := hρ.smul_const v
  rw [hfun, integral_sub hconst hv, integral_smul_const,
    pekarMinimizerDensityRepresentative_mass u hmass henergy, one_smul] at he
  change v - m = m at he
  ext j
  have hj := congrArg (fun z : Spatial.EuclideanSpace3 => z j) he
  change (2 : ℝ) * c j - m j = m j at hj
  change c j = m j
  linarith

end Spatial.Analysis
