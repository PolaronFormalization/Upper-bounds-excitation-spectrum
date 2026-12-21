import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityMeasurableKernel

/-! Fatou's lemma transfers vanishing compact ground-state energies to the
literal weighted ratio-difference kernel of the H¹₀ limit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_equality_limitKernel_zero_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : positiveHalfSpaceGround_realForm n hn v = 0) :
    ∃ F : Spatial.EuclideanSpace3 → ℂ,
      Measurable F ∧
      (F =ᵐ[((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n))]
        v.val.val (SobolevMultiIndex.zero 1)) ∧
      (∀ᵐ t ∂(((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure Spatial.EuclideanSpace3).restrict
          (positiveNormalHalfSpace n))),
        ENNReal.ofReal (positiveHalfSpaceGroundLimitKernel n F t) = 0) := by
  obtain ⟨φ, σ, F, hreal, hσ, hF, hFae, hpoint, henergy⟩ :=
    positiveHalfSpaceGround_equality_measurable_limit n hn v hv
  let ν : Measure Spatial.EuclideanSpace3 :=
    volume.restrict (positiveNormalHalfSpace n)
  let μ : Measure (Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) := ν.prod ν
  let f : ℕ → Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ≥0∞ :=
    fun k t => ENNReal.ofReal (positiveHalfSpaceGroundDifferenceKernel n (φ (σ k)) t)
  let g : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ≥0∞ :=
    fun t => ENNReal.ofReal (positiveHalfSpaceGroundLimitKernel n F t)
  have hfmeas (k : ℕ) : AEMeasurable (f k) μ :=
    (ENNReal.measurable_ofReal.comp
      (positiveHalfSpaceGround_differenceKernel_measurable n (φ (σ k)))).aemeasurable
  have hgmeas : AEMeasurable g μ :=
    (ENNReal.measurable_ofReal.comp
      (positiveHalfSpaceGround_limitKernel_measurable n F hF)).aemeasurable
  have hprod := positiveHalfSpaceGround_differenceKernel_tendsto_ae_prod
    n φ σ F hF hpoint
  have hlim : ∀ᵐ t ∂μ, g t = liminf (fun k => f k t) atTop := by
    filter_upwards [hprod] with t ht
    have ho := (ENNReal.continuous_ofReal.tendsto
      (positiveHalfSpaceGroundLimitKernel n F t)).comp ht
    change Tendsto (fun k => f k t) atTop (𝓝 (g t)) at ho
    exact ho.liminf_eq.symm
  have hupper : Tendsto (fun k => ENNReal.ofReal
      (unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))
        (positiveHalfSpaceOddRealSobolev n (φ (σ k))))) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp henergy
    change Tendsto (fun k => ENNReal.ofReal
      (unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))
        (positiveHalfSpaceOddRealSobolev n (φ (σ k))))) atTop (𝓝 0) at ht
    exact ht
  have hsmall : Tendsto (fun k => ∫⁻ t, f k t ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper
    · intro k
      exact bot_le
    · intro k
      exact positiveHalfSpaceGround_differenceKernel_lintegral_le_form n hn (φ (σ k))
  have hfatou : (∫⁻ t, g t ∂μ) ≤ liminf (fun k => ∫⁻ t, f k t ∂μ) atTop := by
    calc
      _ = ∫⁻ t, liminf (fun k => f k t) atTop ∂μ := lintegral_congr_ae hlim
      _ ≤ _ := lintegral_liminf_le' hfmeas
  have hzero : (∫⁻ t, g t ∂μ) = 0 := by
    have he : liminf (fun k => ∫⁻ t, f k t ∂μ) atTop = 0 := hsmall.liminf_eq
    exact le_zero_iff.mp (hfatou.trans_eq he)
  refine ⟨F, hF, hFae, ?_⟩
  exact (lintegral_eq_zero_iff' hgmeas).mp hzero

end Spatial.Analysis
