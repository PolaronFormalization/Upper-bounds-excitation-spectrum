import ExcitationUpperBound.Analysis.Riesz.RieszConvolution

/-! The positive-kernel pairing behind the Coulomb square identity. Tonelli is
used before asserting finiteness; the singular diagonal is discarded only as a
null set in the two spatial density variables. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis

theorem lintegral_rieszKernelOne_shifted_product {y z : Spatial.EuclideanSpace3}
    (hyz : y ≠ z) :
    (∫⁻ x, ENNReal.ofReal (rieszKernelOne (x - y)) *
      ENNReal.ofReal (rieszKernelOne (x - z))) =
        ENNReal.ofReal (rieszKernelTwo (y - z)) := by
  have hm : Measurable (fun x : Spatial.EuclideanSpace3 =>
      ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (rieszKernelOne (x - z))) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp
      (measurable_id.sub measurable_const))).mul
        (ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp
          (measurable_id.sub measurable_const)))
  have htr : MeasurePreserving (fun x : Spatial.EuclideanSpace3 => x + z)
      (volume : Measure Spatial.EuclideanSpace3) volume :=
    measurePreserving_add_right volume z
  rw [← htr.lintegral_comp hm]
  have he (x : Spatial.EuclideanSpace3) :
      rieszKernelOne (x + z - y) = rieszKernelOne ((y - z) - x) := by
    unfold rieszKernelOne
    rw [show x + z - y = -((y - z) - x) by abel, norm_neg]
  simpa only [he, add_sub_cancel_right] using
    (lintegral_rieszKernelOne_product (sub_ne_zero.mpr hyz))

private def rieszDensityKernel (ρ : Spatial.EuclideanSpace3 → ℝ≥0∞)
    (x y : Spatial.EuclideanSpace3) : ℝ≥0∞ :=
  ENNReal.ofReal (rieszKernelOne (x - y)) * ρ y

private lemma measurable_rieszDensityKernel {ρ : Spatial.EuclideanSpace3 → ℝ≥0∞}
    (hρ : Measurable ρ) : Measurable (Function.uncurry (rieszDensityKernel ρ)) := by
  exact (ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp
    (measurable_fst.sub measurable_snd))).mul (hρ.comp measurable_snd)

/-- Exact nonnegative extended square pairing, requiring no prior integrability
of the density. The ordinary test identity follows by finiteness and `toReal`. -/
theorem lintegral_rieszDensityKernel_sq {ρ : Spatial.EuclideanSpace3 → ℝ≥0∞}
    (hρ : Measurable ρ) :
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal (rieszKernelOne (x - y)) * ρ y) ^ (2 : ℕ)) =
      ∫⁻ q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        (ρ q.1 * ρ q.2) * ENNReal.ofReal (rieszKernelTwo (q.1 - q.2)) := by
  let P := Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3
  let F : Spatial.EuclideanSpace3 → P → ℝ≥0∞ := fun x q =>
    rieszDensityKernel ρ x q.1 * rieszDensityKernel ρ x q.2
  change (∫⁻ x, (∫⁻ y, rieszDensityKernel ρ x y) ^ (2 : ℕ)) = _
  have hK := measurable_rieszDensityKernel hρ
  have hfst : Measurable (fun p : Spatial.EuclideanSpace3 × P => (p.1, p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hsnd : Measurable (fun p : Spatial.EuclideanSpace3 × P => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hF : Measurable (Function.uncurry F) := by
    have hh := (hK.comp hfst).mul (hK.comp hsnd)
    simpa only [Function.comp_def, Function.uncurry_def, Pi.mul_def, F] using hh
  have hsq (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, rieszDensityKernel ρ x y) ^ (2 : ℕ) = ∫⁻ q : P, F x q := by
    have hm := hK.of_uncurry_left (x := x)
    rw [show (volume : Measure P) =
      (volume : Measure Spatial.EuclideanSpace3).prod volume from rfl, pow_two]
    exact (lintegral_prod_mul (μ := (volume : Measure Spatial.EuclideanSpace3))
      (ν := (volume : Measure Spatial.EuclideanSpace3)) hm.aemeasurable hm.aemeasurable).symm
  simp_rw [hsq]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr_ae
  have hdiag : ∀ᵐ q : P ∂volume.prod volume, q.1 ≠ q.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
    exact Filter.Eventually.of_forall (fun y => by rw [ae_iff]; simp)
  filter_upwards [hdiag] with q hq
  have hm : Measurable (fun x : Spatial.EuclideanSpace3 =>
      ENNReal.ofReal (rieszKernelOne (x - q.1)) * ENNReal.ofReal (rieszKernelOne (x - q.2))) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp
      (measurable_id.sub measurable_const))).mul
        (ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp
          (measurable_id.sub measurable_const)))
  calc
    (∫⁻ x, F x q) = ∫⁻ x, (ENNReal.ofReal (rieszKernelOne (x - q.1)) *
        ENNReal.ofReal (rieszKernelOne (x - q.2))) * (ρ q.1 * ρ q.2) := by
      apply lintegral_congr
      intro x
      dsimp [F, rieszDensityKernel]
      ring
    _ = (∫⁻ x, ENNReal.ofReal (rieszKernelOne (x - q.1)) *
        ENNReal.ofReal (rieszKernelOne (x - q.2))) * (ρ q.1 * ρ q.2) :=
      lintegral_mul_const _ hm
    _ = _ := by rw [lintegral_rieszKernelOne_shifted_product hq, mul_comm]

end Spatial.Analysis
