import ExcitationUpperBound.Pekar.ComplexSmoothness

/-! The actual smooth, everywhere nonvanishing modulus quotient for the
constant-phase argument. The kinetic equality is the verified minimizer one. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

/-- The smooth positive modulus representative and the smooth unit-modulus
quotient of the original complex minimizer, with exact kinetic equality. -/
theorem exists_pekar_smooth_modulus_quotient (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ v : SobolevRealWeakSpace 1,
      ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1 ∧
      sobolevGradientNorm (SobolevRealWeakSpace.toComplex v) ^ 2 = sobolevGradientNorm u ^ 2 ∧
      ContDiff ℝ ∞ (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v)) ∧
      (∀ x, 0 < (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) x).re) ∧
      (∀ x, pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) x =
        (‖pekarMinimizerRepresentative u x‖ : ℂ)) ∧
      ∃ z : Spatial.EuclideanSpace3 → ℂ,
        ContDiff ℝ ∞ z ∧ (∀ x, ‖z x‖ = 1) ∧
        (∀ x, pekarMinimizerRepresentative u x =
          pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) x * z x) := by
  obtain ⟨v, hv, hpos, hm, he, hkin⟩ := exists_pekar_modulus_minimizer u hmass henergy
  let w := SobolevRealWeakSpace.toComplex v
  have hwEnergy : pekarElectronEnergy w = pekarMassEnergy 1 := he.trans henergy
  have hreal : ∀ᵐ x ∂volume, (w.val (SobolevMultiIndex.zero 1) x).im = 0 :=
    SobolevRealWeakSpace.coordinate_ae_real v (SobolevMultiIndex.zero 1)
  let U := pekarMinimizerRepresentative u
  let ψ := pekarMinimizerRepresentative w
  have hU : ContDiff ℝ ∞ U := (pekar_complex_minimizer_smooth u hmass henergy).1
  have hψ : ContDiff ℝ ∞ ψ := (pekar_complex_minimizer_smooth w hm hwEnergy).1
  have hψpos (x : Spatial.EuclideanSpace3) : 0 < (ψ x).re :=
    pekarMinimizerRepresentative_re_pos w hm hreal hpos x
  have hψae : ψ =ᵐ[volume] (fun x => (‖U x‖ : ℂ)) := by
    filter_upwards [pekarMinimizerRepresentative_ae w hm hwEnergy, hv,
      pekarMinimizerRepresentative_ae u hmass henergy] with x hw hvx hux
    change w.val (SobolevMultiIndex.zero 1) x = ψ x at hw
    change u.val (SobolevMultiIndex.zero 1) x = U x at hux
    change ψ x = (‖U x‖ : ℂ)
    rw [← hw]
    change v.val (SobolevMultiIndex.zero 1) x = (‖U x‖ : ℂ)
    rw [hvx, hux]
  have hψeq : ψ = (fun x => (‖U x‖ : ℂ)) :=
    continuous_eq_of_ae_eq_volume hψ.continuous
      (Complex.continuous_ofReal.comp hU.continuous.norm) hψae
  have hψne (x : Spatial.EuclideanSpace3) : ψ x ≠ 0 := by
    intro hx
    have hp := hψpos x
    rw [hx, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  let z := fun x => U x / ψ x
  have hz : ContDiff ℝ ∞ z := by
    simpa only [z, div_eq_mul_inv] using hU.mul (hψ.fun_inv hψne)
  have hnorm (x : Spatial.EuclideanSpace3) : ‖z x‖ = 1 := by
    have heq : ‖ψ x‖ = ‖U x‖ := by
      rw [congrFun hψeq x, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    change ‖U x / ψ x‖ = 1
    rw [norm_div, ← heq]
    exact div_self (norm_ne_zero_iff.mpr (hψne x))
  have hfactor (x : Spatial.EuclideanSpace3) : U x = ψ x * z x := by
    change U x = ψ x * (U x / ψ x)
    field_simp [hψne x] <;> ring
  exact ⟨v, hm, hwEnergy, hkin, hψ, hψpos, congrFun hψeq, z, hz, hnorm, hfactor⟩

end Spatial.Analysis
