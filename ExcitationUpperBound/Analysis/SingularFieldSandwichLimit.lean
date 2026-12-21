import ExcitationUpperBound.Analysis.SingularFieldSandwich

/-! Norm convergence of the actual finite-cutoff field sandwiches on the
original number-half graph, through all positive real cutoffs. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {I : Type*}
private theorem numberHalfExponent_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) numberHalfExponent_nonneg
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
  (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
  (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)

theorem transformedSmoothedField_sub (g h : Spatial.Bosons.OneBoson) :
    transformedSmoothedField m hm hr hb hp A y b T S (g-h) =
      transformedSmoothedField m hm hr hb hp A y b T S g -
        transformedSmoothedField m hm hr hb hp A y b T S h := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [transformedSmoothedField, transformedSmoothedAnnihilation,
    transformedSmoothedCreation, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, transformedTranslatedAnnihilation_sub,
    transformedTranslatedCreation_sub, sub_apply, map_sub]
  abel

variable (c : ℝ)

def cutoffFieldSandwich (ℓ : PositiveCutoff) : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  transformedSmoothedField m hm hr hb hp A y b T S
    (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)

theorem cutoffFieldSandwich_difference (R : ℝ) (hR : 0 < R)
    (ℓ μ : PositiveCutoff) (hℓ : R ≤ ℓ.val) (hμ : R ≤ μ.val) :
    ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ -
      cutoffFieldSandwich m hm hr hb hp A y b T S c μ‖ ≤
        fieldSandwichUltravioletConstant T S r c A / Real.sqrt R := by
  have hC := fieldSandwichUltravioletConstant_nonneg hr A T S c
  have hord (L M : PositiveCutoff) (h : L.val ≤ M.val) :
      ‖cutoffFieldSandwich m hm hr hb hp A y b T S c M -
        cutoffFieldSandwich m hm hr hb hp A y b T S c L‖ ≤
        fieldSandwichUltravioletConstant T S r c A / Real.sqrt L.val := by
    rw [cutoffFieldSandwich, cutoffFieldSandwich, ← transformedSmoothedField_sub]
    exact transformedSmoothedField_band_norm m hm hr hb hp A y b T S c L.val M.val L.property h
  by_cases h : ℓ.val ≤ μ.val
  · rw [norm_sub_rev (cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ)
      (cutoffFieldSandwich m hm hr hb hp A y b T S c μ)]
    exact (hord ℓ μ h).trans
      (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hℓ))
  · exact (hord μ ℓ (le_of_not_ge h)).trans
      (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hμ))

theorem cutoffFieldSandwich_cauchy :
    CauchySeq (fun n => cutoffFieldSandwich m hm hr hb hp A y b T S c (positiveNatCutoff n)) := by
  have herr : Tendsto (fun R : ℝ => fieldSandwichUltravioletConstant T S r c A / Real.sqrt R)
      atTop (𝓝 0) := Real.tendsto_sqrt_atTop.const_div_atTop _
  apply (Metric.cauchySeq_iff
    (u := fun n => cutoffFieldSandwich m hm hr hb hp A y b T S c (positiveNatCutoff n))).mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine ⟨N, fun n hn k hk => ?_⟩
  have hℓ : R ≤ (positiveNatCutoff n).val := by
    change R ≤ (n : ℝ) + 1
    have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hμ : R ≤ (positiveNatCutoff k).val := by
    change R ≤ (k : ℝ) + 1
    have hh : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [dist_eq_norm (cutoffFieldSandwich m hm hr hb hp A y b T S c (positiveNatCutoff n))
    (cutoffFieldSandwich m hm hr hb hp A y b T S c (positiveNatCutoff k))]
  exact (cutoffFieldSandwich_difference m hm hr hb hp A y b T S c R hR _ _ hℓ hμ).trans_lt
    (hR₀ R (le_max_left _ _))

/-- The actual singular field between smoothing electron operators. -/
def singularFieldSandwich : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  (cauchySeq_tendsto_of_complete
    (cutoffFieldSandwich_cauchy m hm hr hb hp A y b T S c)).choose

theorem singularFieldSandwich_nat_tendsto :
    Tendsto (fun n => cutoffFieldSandwich m hm hr hb hp A y b T S c (positiveNatCutoff n))
      atTop (𝓝 (singularFieldSandwich m hm hr hb hp A y b T S c)) :=
  (cauchySeq_tendsto_of_complete
    (cutoffFieldSandwich_cauchy m hm hr hb hp A y b T S c)).choose_spec

theorem singularFieldSandwich_error (R : ℝ) (hR : 0 < R)
    (ℓ : PositiveCutoff) (hℓ : R ≤ ℓ.val) :
    ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ -
      singularFieldSandwich m hm hr hb hp A y b T S c‖ ≤
        fieldSandwichUltravioletConstant T S r c A / Real.sqrt R := by
  have hc : Continuous (fun B : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace =>
      ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ - B‖) := by
    have hd := Continuous.dist (α := NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace)
      (β := NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace)
      (f := fun _ => cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ) (g := id)
      continuous_const continuous_id
    have he : (fun B : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace =>
        dist (cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ) B) =
      (fun B => ‖cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ - B‖) := by
      funext B
      exact dist_eq_norm (cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ) B
    change Continuous (fun B : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace =>
      dist (cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ) B) at hd
    rw [he] at hd
    exact hd
  have ht := (hc.tendsto _).comp (singularFieldSandwich_nat_tendsto m hm hr hb hp A y b T S c)
  apply le_of_tendsto ht
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  apply cutoffFieldSandwich_difference m hm hr hb hp A y b T S c R hR ℓ (positiveNatCutoff n) hℓ
  change R ≤ (n : ℝ)+1
  have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem singularFieldSandwich_tendsto :
    Tendsto (cutoffFieldSandwich m hm hr hb hp A y b T S c) atTop
      (𝓝 (singularFieldSandwich m hm hr hb hp A y b T S c)) := by
  have herr : Tendsto (fun R : ℝ => fieldSandwichUltravioletConstant T S r c A / Real.sqrt R)
      atTop (𝓝 0) := Real.tendsto_sqrt_atTop.const_div_atTop _
  apply (Metric.tendsto_atTop (u := cutoffFieldSandwich m hm hr hb hp A y b T S c)
    (a := singularFieldSandwich m hm hr hb hp A y b T S c)).mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(⟨R,hR⟩ : PositiveCutoff),fun ℓ hℓ => ?_⟩
  rw [dist_eq_norm (cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ)
    (singularFieldSandwich m hm hr hb hp A y b T S c)]
  exact (singularFieldSandwich_error m hm hr hb hp A y b T S c R hR ℓ hℓ).trans_lt
    (hR₀ R (le_max_left _ _))

theorem singularFieldSandwich_pairing_tendsto (u : NG) (v : Spatial.Bosons.ElectronPhononSpace) :
    Tendsto (fun ℓ : PositiveCutoff => ⟪v,cutoffFieldSandwich m hm hr hb hp A y b T S c ℓ u⟫_ℂ)
      atTop (𝓝 ⟪v,singularFieldSandwich m hm hr hb hp A y b T S c u⟫_ℂ) :=
  tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℂ Spatial.Bosons.ElectronPhononSpace u).continuous.tendsto _).comp
    (singularFieldSandwich_tendsto m hm hr hb hp A y b T S c))

end Spatial.Analysis
