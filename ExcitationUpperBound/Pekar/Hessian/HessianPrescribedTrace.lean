import ExcitationUpperBound.Pekar.Hessian.HessianRealGramOperator

/-! Literal prescribed-basis finite traces and their convergent column sum.
No general trace ideal or unproved basis-independence theorem is used. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

lemma rationalFieldProjection_basis (N j : ℕ) :
    rationalFieldProjection N (rationalFieldBasis j) = if j < N then rationalFieldBasis j else 0 := by
  classical
  simp [rationalFieldProjection, hessianRealFiniteProjection,
    orthonormal_iff_ite.mp orthonormal_rationalFieldBasis, Finset.sum_ite_eq']

lemma rationalFieldProjection_inner (N : ℕ) (f : F) {j : ℕ} (hj : j < N) :
    ⟪rationalFieldBasis j, rationalFieldProjection N f⟫_ℝ = ⟪rationalFieldBasis j, f⟫_ℝ :=
  orthonormal_rationalFieldBasis.inner_right_sum _ (Finset.mem_range.mpr hj)

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- The actual first-N real diagonal sum in the prescribed field basis. -/
def responseRealTracePartial (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ⟪rationalFieldBasis j,
    realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ

/-- The prescribed-basis column sum; summability is proved below. -/
def responseRealTrace : ℝ :=
  ∑' j, ⟪rationalFieldBasis j,
    realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ

lemma responseRealTracePartial_eq_response (N : ℕ) :
    responseRealTracePartial u hmass henergy r hr hpos hu ψ h3 N =
      ∑ j ∈ Finset.range N, pekarElectronForm u
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion (rationalFieldBasis j))) := by
  simp only [responseRealTracePartial, realResponseGramOperator_diagonal]

/-- The finite compression P_N K P_N has exactly this diagonal sum. -/
theorem responseRealTracePartial_eq_compression (N : ℕ) :
    responseRealTracePartial u hmass henergy r hr hpos hu ψ h3 N =
      ∑ j ∈ Finset.range N, ⟪rationalFieldBasis j,
        rationalFieldProjection N (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3
          (rationalFieldProjection N (rationalFieldBasis j)))⟫_ℝ := by
  unfold responseRealTracePartial
  apply Finset.sum_congr rfl
  intro j hj
  rw [rationalFieldProjection_inner N _ (Finset.mem_range.mp hj),
    rationalFieldProjection_basis, if_pos (Finset.mem_range.mp hj)]

lemma responseRealTrace_diagonal_nonneg (j : ℕ) :
    0 ≤ ⟪rationalFieldBasis j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ := by
  rw [realResponseGramOperator_diagonal]
  exact pekarElectronForm_nonneg u hmass henergy _

/-- The actual prescribed trace series is summable by the proved column estimate. -/
theorem responseRealTrace_summable
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Summable (fun j => ⟪rationalFieldBasis j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  have hs := hessianElectronResponse_energy_column_summable u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_pekarElectronOrthogonal u h).mp hh)).1)
    (fun j => hessianRealFieldInclusion (rationalFieldBasis j))
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)
  simpa only [realResponseGramOperator_diagonal] using hs

/-- Finite PN traces converge to their genuine finite column sum. -/
theorem responseRealTracePartial_tendsto
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Tendsto (responseRealTracePartial u hmass henergy r hr hpos hu ψ h3)
      atTop (𝓝 (responseRealTrace u hmass henergy r hr hpos hu ψ h3)) :=
  (responseRealTrace_summable u hmass henergy r hr hpos hu ψ h3 h1 h2).hasSum.tendsto_sum_nat

lemma responseRealTracePartial_le_trace
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) (N : ℕ) :
    responseRealTracePartial u hmass henergy r hr hpos hu ψ h3 N ≤
      responseRealTrace u hmass henergy r hr hpos hu ψ h3 :=
  (responseRealTrace_summable u hmass henergy r hr hpos hu ψ h3 h1 h2).sum_le_tsum
    (Finset.range N) (fun j _ => responseRealTrace_diagonal_nonneg u hmass henergy r hr hpos hu ψ h3 j)

/-- The actual trace has the concrete bound inherited from the normalized momentum kernel. -/
theorem exists_responseRealTrace_bound
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ∃ c : ℝ, 0 < c ∧ responseRealTrace u hmass henergy r hr hpos hu ψ h3 ≤
      (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  simp only [responseRealTrace, realResponseGramOperator_diagonal]
  exact hessianElectronResponse_energy_column_tsum_le u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_pekarElectronOrthogonal u h).mp hh)).1)
    (fun j => hessianRealFieldInclusion (rationalFieldBasis j))
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)

/-- The prescribed finite-trace tail vanishes, with no formal trace assumption. -/
theorem responseRealTrace_tail_tendsto_zero
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Tendsto (fun N => responseRealTrace u hmass henergy r hr hpos hu ψ h3 -
      responseRealTracePartial u hmass henergy r hr hpos hu ψ h3 N) atTop (𝓝 0) := by
  have hc : Tendsto (fun _N : ℕ => responseRealTrace u hmass henergy r hr hpos hu ψ h3)
      atTop (𝓝 (responseRealTrace u hmass henergy r hr hpos hu ψ h3)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub
    (responseRealTracePartial_tendsto u hmass henergy r hr hpos hu ψ h3 h1 h2)

end Spatial.Analysis
