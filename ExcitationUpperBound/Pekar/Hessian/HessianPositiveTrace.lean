import ExcitationUpperBound.Pekar.Hessian.HessianPrescribedTrace

/-! The blueprint's positive trace convention, specialized to the actual
real Hessian. Finiteness follows from finite-family columns. No infinite
trace-ideal API or unproved eigenbasis enumeration is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff ENNReal Topology
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Exactly the source supremum over finite real-orthonormal families. -/
def responsePositiveTrace (K : F →L[ℝ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (f : Fin n → F) (_hf : Orthonormal ℝ f),
    ENNReal.ofReal (∑ j, ⟪f j, K (f j)⟫_ℝ)

lemma responsePositiveTrace_family_le (K : F →L[ℝ] F) {n : ℕ}
    (f : Fin n → F) (hf : Orthonormal ℝ f) :
    ENNReal.ofReal (∑ j, ⟪f j, K (f j)⟫_ℝ) ≤ responsePositiveTrace K :=
  le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- The universal family estimate bounds the literal supremum, not just
one chosen diagonal series. -/
theorem exists_responsePositiveTrace_bound
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ∃ c : ℝ, 0 < c ∧
      responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ≤
        ENNReal.ofReal ((4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  apply iSup_le
  intro n
  apply iSup_le
  intro f
  apply iSup_le
  intro hf
  apply ENNReal.ofReal_le_ofReal
  simp only [realResponseGramOperator_diagonal]
  exact hessianElectronResponse_real_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_pekarElectronOrthogonal u h).mp hh)).1) f hf

/-- The positive trace of K is finite in the exact source convention. -/
theorem responsePositiveTrace_ne_top
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ≠ (⊤ : ℝ≥0∞) := by
  obtain ⟨c, hc, hb⟩ := exists_responsePositiveTrace_bound u hmass henergy r hr hpos hu ψ h3 h1 h2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

/-- Each literal finite prescribed PN trace lies below the positive trace. -/
lemma responsePositiveTrace_prescribed_partial_le (N : ℕ) :
    ENNReal.ofReal (responseRealTracePartial u hmass henergy r hr hpos hu ψ h3 N) ≤
      responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  have hb := responsePositiveTrace_family_le
    (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)
    (fun j : Fin N => rationalFieldBasis j)
    (orthonormal_rationalFieldBasis.comp Fin.val Fin.val_injective)
  have he : (∑ j : Fin N, ⟪rationalFieldBasis j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) =
      responseRealTracePartial u hmass henergy r hr hpos hu ψ h3 N :=
    by
      unfold responseRealTracePartial
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ⟪rationalFieldBasis j,
        realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) N
  rwa [he] at hb

/-- Passing the proved PN limit identifies the prescribed sum as a lower
bound for the same finite-family supremum. -/
theorem responsePositiveTrace_prescribed_sum_le
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ENNReal.ofReal (responseRealTrace u hmass henergy r hr hpos hu ψ h3) ≤
      responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (responseRealTracePartial_tendsto u hmass henergy r hr hpos hu ψ h3 h1 h2))
  exact Eventually.of_forall (fun N => responsePositiveTrace_prescribed_partial_le u hmass henergy r hr hpos hu ψ h3 N)

/-- Every actual orthonormal eigenvector sequence, including repeated
eigenvalues with their multiplicities, has a summable nonnegative eigenvalue
sequence. No existence or completeness of an eigenvector list is assumed. -/
theorem realResponseGramOperator_eigenvalues_summable
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (e : ℕ → F) (he : Orthonormal ℝ e) (lam : ℕ → ℝ)
    (hlam : ∀ j, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (e j) = lam j • e j) :
    (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ (∑' j, lam j) ≤
      (responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)).toReal := by
  have hdiag (j : ℕ) : ⟪e j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (e j)⟫_ℝ = lam j := by
    rw [hlam j, real_inner_smul_right, real_inner_self_eq_norm_sq, he.norm_eq_one j]
    norm_num
  have hnon (j : ℕ) : 0 ≤ lam j := by
    rw [← hdiag j, realResponseGramOperator_diagonal]
    exact pekarElectronForm_nonneg u hmass henergy _
  have htop := responsePositiveTrace_ne_top u hmass henergy r hr hpos hu ψ h3 h1 h2
  have hb (N : ℕ) : (∑ j ∈ Finset.range N, lam j) ≤
      (responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)).toReal := by
    have hp := responsePositiveTrace_family_le
      (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)
      (fun j : Fin N => e j) (he.comp Fin.val Fin.val_injective)
    simp_rw [hdiag] at hp
    rw [Fin.sum_univ_eq_sum_range lam N] at hp
    have hr := ENNReal.toReal_mono htop hp
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => hnon j))] at hr
  exact ⟨hnon, summable_of_sum_range_le hnon hb, Real.tsum_le_of_sum_range_le hnon hb⟩

/-- The exact positive compact finite-trace assertion for the actual real
Hessian. The later internal κ-basis identity is a distinct spectral result. -/
theorem responseTraceEstimate
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    IsCompactOperator (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ∧
      (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive ∧
      responsePositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ≠ (⊤ : ℝ≥0∞) :=
  ⟨isCompactOperator_realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 h1 h2,
    realResponseGramOperator_positive u hmass henergy r hr hpos hu ψ h3,
    responsePositiveTrace_ne_top u hmass henergy r hr hpos hu ψ h3 h1 h2⟩

end Spatial.Analysis
