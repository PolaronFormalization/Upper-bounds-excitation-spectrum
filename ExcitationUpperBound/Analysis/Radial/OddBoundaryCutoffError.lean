import ExcitationUpperBound.Analysis.HalfSpaceBoundaryProfile
import ExcitationUpperBound.Analysis.CompactOddBoundary
import StrongCoupling.Spatial.Analysis.L2Domination

/-! The actual boundary derivative error for a compact odd test tends to zero
in canonical L². Uniform transition-layer domination and pointwise eventual
vanishing replace an unnecessary separate slab-volume rate calculation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

def oddBoundaryCutoffError (n : Spatial.EuclideanSpace3) (ε : ℝ) (j : Fin 3)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) : ℂ :=
  fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (momentumAxis j) • φ.val x

lemma oddBoundaryCutoffError_memLp (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (j : Fin 3) (φ : CompactSchwartzTest) : MemLp (oddBoundaryCutoffError n ε j φ) 2 volume := by
  have hc : Continuous (fun x => fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (momentumAxis j)) :=
    ((halfSpaceBoundaryCutoff_contDiff n ε).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hc.smul φ.val.continuous).memLp_of_hasCompactSupport φ.property.smul_left

def oddBoundaryCutoffErrorClass (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (j : Fin 3) (φ : CompactSchwartzTest) : Spatial.OnePhonon :=
  (oddBoundaryCutoffError_memLp n ε j φ).toLp (oddBoundaryCutoffError n ε j φ)

lemma oddBoundaryCutoffErrorClass_ae (n : Spatial.EuclideanSpace3) (ε : ℝ)
    (j : Fin 3) (φ : CompactSchwartzTest) :
    oddBoundaryCutoffErrorClass n ε j φ =ᵐ[volume] oddBoundaryCutoffError n ε j φ :=
  MemLp.coeFn_toLp _

private lemma oddBoundaryCutoffError_eq_zero (n x : Spatial.EuclideanSpace3)
    (ε : ℝ) (j : Fin 3) (φ : CompactSchwartzTest)
    (hθ : deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) = 0) :
    oddBoundaryCutoffError n ε j φ x = 0 := by
  rw [oddBoundaryCutoffError, fderiv_halfSpaceBoundaryCutoff_axis, hθ]
  simp

/-- A genuine compactly supported L² majorant bounds the whole positive-scale
family of actual errors, using oddness only through its proved linear bound. -/
theorem exists_oddBoundaryCutoffError_majorant
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : CompactSchwartzTest)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x) :
    ∃ G : Spatial.EuclideanSpace3 → ℝ, Measurable G ∧ Integrable (fun x => G x ^ 2) volume ∧
      ∀ ε : ℝ, 0 < ε → ∀ j : Fin 3, ∀ x : Spatial.EuclideanSpace3,
        ‖oddBoundaryCutoffError n ε j φ x‖ ≤ G x := by
  obtain ⟨M, hM, hφ⟩ := compactTestOdd_normalCoordinate_bound n hn φ hodd
  obtain ⟨K, hK, hcut⟩ := exists_halfSpaceBoundaryCutoff_fderiv_bound
  let C := 2 * M * K
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hM) hK
  let G := (tsupport φ.val).indicator (fun _ => C)
  have hs : MeasurableSet (tsupport φ.val) := (isClosed_tsupport _).measurableSet
  have hg : Measurable G := measurable_const.indicator hs
  have hlp : MemLp G 2 (volume : Measure Spatial.EuclideanSpace3) :=
    memLp_indicator_const 2 hs.nullMeasurableSet C (.inr φ.property.measure_lt_top.ne)
  refine ⟨G, hg, (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hlp, ?_⟩
  intro ε hε j x
  by_cases hx : x ∈ tsupport φ.val
  · rw [show G x = C from Set.indicator_of_mem hx _]
    by_cases hθ : deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) = 0
    · rw [oddBoundaryCutoffError_eq_zero n x ε j φ hθ, norm_zero]
      exact hC
    · have hm : ε⁻¹ * ⟪n, x⟫_ℝ ∈ tsupport (deriv halfSpaceBoundaryProfile) := subset_closure hθ
      have ht := tsupport_deriv_halfSpaceBoundaryProfile hm
      have hlo : ε ≤ ⟪n, x⟫_ℝ := by
        have hh : 1 ≤ ⟪n, x⟫_ℝ / ε := by simpa only [inv_mul_eq_div] using ht.1
        simpa only [one_mul] using (le_div_iff₀ hε).mp hh
      have hhi : ⟪n, x⟫_ℝ ≤ 2 * ε := by
        have hh : ⟪n, x⟫_ℝ / ε ≤ 2 := by simpa only [inv_mul_eq_div] using ht.2
        exact (div_le_iff₀ hε).mp hh
      have hd : ‖fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (momentumAxis j)‖ ≤ K / ε :=
        ((fderiv ℝ (halfSpaceBoundaryCutoff n ε) x).le_opNorm _).trans
          (by rw [momentumAxis_norm, mul_one]; exact hcut n hn ε hε x)
      have hp : ‖φ.val x‖ ≤ M * (2 * ε) := by
        have hb := hφ x
        rw [abs_of_nonneg (hε.le.trans hlo)] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left hhi hM)
      calc
        ‖oddBoundaryCutoffError n ε j φ x‖ =
            ‖fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (momentumAxis j)‖ * ‖φ.val x‖ := norm_smul _ _
        _ ≤ (K / ε) * (M * (2 * ε)) :=
          mul_le_mul hd hp (norm_nonneg _) (div_nonneg hK hε.le)
        _ = C := by
          dsimp [C]
          field_simp [hε.ne']
          <;> ring
  · have hφx : φ.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [show G x = 0 from Set.indicator_of_notMem hx _]
    simp only [oddBoundaryCutoffError, hφx, smul_zero, norm_zero, le_refl]

/-- The exact boundary error class converges strongly to zero for any positive
sequence of scales tending to zero. No rate or slab-volume identity is assumed. -/
theorem tendsto_oddBoundaryCutoffErrorClass_zero
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : CompactSchwartzTest)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0)) (j : Fin 3) :
    Tendsto (fun k => oddBoundaryCutoffErrorClass n (ε k) j φ) atTop (𝓝 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable (oddBoundaryCutoffError n (ε k) j φ) volume :=
    (oddBoundaryCutoffError_memLp n (ε k) j φ).aestronglyMeasurable
  have hl : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      Tendsto (fun k => oddBoundaryCutoffError n (ε k) j φ x) atTop (𝓝 (0 : ℂ)) := by
    apply Eventually.of_forall
    intro x
    by_cases hz : ⟪n, x⟫_ℝ = 0
    · have hφx := odd_normalReflection_vanishes_on_plane n hn φ.val hodd x hz
      have he (k : ℕ) : oddBoundaryCutoffError n (ε k) j φ x = 0 := by
        simp only [oddBoundaryCutoffError, hφx, smul_zero]
      simpa only [he] using (tendsto_const_nhds (x := (0 : ℂ)))
    · rcases lt_or_gt_of_ne hz with hneg | hpos
      · have he (k : ℕ) : oddBoundaryCutoffError n (ε k) j φ x = 0 := by
          apply oddBoundaryCutoffError_eq_zero
          apply deriv_halfSpaceBoundaryProfile_eq_zero_left
          rw [inv_mul_eq_div]
          exact (div_lt_one (hε k)).mpr (hneg.trans (hε k))
        simpa only [he] using (tendsto_const_nhds (x := (0 : ℂ)))
      · apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hpos))] with k hk
        symm
        apply oddBoundaryCutoffError_eq_zero
        apply deriv_halfSpaceBoundaryProfile_eq_zero_right
        rw [inv_mul_eq_div]
        exact (lt_div_iff₀ (hε k)).mpr (by linarith)
  obtain ⟨G, hg, hi, hb⟩ := exists_oddBoundaryCutoffError_majorant n hn φ hodd
  obtain ⟨hs, hz, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) hm hl hg hi
    (fun k => Eventually.of_forall (hb (ε k) (hε k) j))
  have he (k : ℕ) : (hs k).toLp (oddBoundaryCutoffError n (ε k) j φ) =
      oddBoundaryCutoffErrorClass n (ε k) j φ :=
    Lp.ext ((hs k).coeFn_toLp.trans (oddBoundaryCutoffErrorClass_ae _ _ _ _).symm)
  have he0 : hz.toLp (fun _ : Spatial.EuclideanSpace3 => (0 : ℂ)) = 0 :=
    Lp.ext (hz.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, he0] using ht

end Spatial.Analysis
