import ExcitationUpperBound.Analysis.RationalBoxFieldFamily
import ExcitationUpperBound.Analysis.Gaussian.CubicalRestriction
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactMollification
import ExcitationUpperBound.Analysis.LpTranslations

/-! Dense real span of the literal rational boxes. The approximation uses
actual cubical means of canonical compact tests on one containing rational
cube, followed by the canonical real-part map. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private def fieldRealPart : Spatial.OnePhonon →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  Complex.reCLM.compLpL 2 volume

private lemma fieldRealPart_ae (f : Spatial.OnePhonon) :
    fieldRealPart f =ᵐ[volume] (fun x => (f x).re) := Complex.reCLM.coeFn_compLpL f

private lemma fieldRealPart_inclusion (f : Lp ℝ 2 (volume : Measure E)) :
    fieldRealPart (hessianRealFieldInclusion f) = f := by
  apply Lp.ext
  filter_upwards [fieldRealPart_ae (hessianRealFieldInclusion f),
    hessianRealFieldInclusion_ae f] with x hx hy
  rw [hx, hy, Complex.ofReal_re]

private lemma fieldRealPart_complex_smul (z : ℂ)
    (f : Lp ℝ 2 (volume : Measure E)) :
    fieldRealPart (z • hessianRealFieldInclusion f) = z.re • f := by
  apply Lp.ext
  filter_upwards [fieldRealPart_ae (z • hessianRealFieldInclusion f),
    Lp.coeFn_smul z (hessianRealFieldInclusion f), hessianRealFieldInclusion_ae f,
    Lp.coeFn_smul z.re f] with x hx hy hz ht
  rw [hx, hy, ht]
  simp only [Pi.smul_apply]
  rw [hz]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

private def rationalGridBox (a b : ℚ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (i : Fin 3 → Fin N) : RationalFieldBoxIndex :=
  ⟨(fun j => a + (i j : ℚ) * ((b - a) / N),
    fun j => a + (i j : ℚ) * ((b - a) / N) + (b - a) / N), by
      intro j
      have hp : (0 : ℚ) < (b - a) / N := div_pos (sub_pos.mpr hab) (by exact_mod_cast hN)
      linarith⟩

private lemma rationalFieldBox_grid (a b : ℚ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (i : Fin 3 → Fin N) :
    rationalFieldBox (rationalGridBox a b hab N hN i) = cubicalCell (a : ℝ) b N i := by
  ext x
  simp [rationalFieldBox, rationalGridBox, cubicalCell, halfOpenCoordinateCube,
    cubicalLowerCorner, cubicalMesh]

private lemma cubicalCellIndicator_eq_realBox (a b : ℚ) (hab : a < b)
    (N : ℕ) (hN : 0 < N) (i : Fin 3 → Fin N) :
    cubicalCellIndicator (a : ℝ) b N (by exact_mod_cast hab) hN i =
      hessianRealFieldInclusion (rationalFieldBoxIndicator (rationalGridBox a b hab N hN i)) := by
  apply Lp.ext
  filter_upwards [cubicalCellIndicator_ae (a : ℝ) b N (by exact_mod_cast hab) hN i,
    hessianRealFieldInclusion_ae (rationalFieldBoxIndicator (rationalGridBox a b hab N hN i)),
    rationalFieldBoxIndicator_ae (rationalGridBox a b hab N hN i)] with x hx hy hz
  rw [hx, hy, hz, rationalFieldBox_grid]
  by_cases ht : x ∈ cubicalCell (a : ℝ) b N i
  · simp only [indicator_of_mem ht, Complex.ofReal_one]
  · simp only [indicator_of_notMem ht, Complex.ofReal_zero]

private lemma realPart_cubicalAverages_mem_span (a b : ℚ) (hab : a < b)
    (N : ℕ) (hN : 0 < N) (f : Spatial.OnePhonon) :
    fieldRealPart (cubicalAverages (a : ℝ) b N (by exact_mod_cast hab) hN f) ∈
      Submodule.span ℝ (Set.range rationalFieldBoxIndicator) := by
  rw [cubicalAverages_apply, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [cubicalCellIndicator_eq_realBox a b hab N hN i, fieldRealPart_complex_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma compactTest_global_cubical_error (φ : CompactSchwartzTest)
    (a b : ℝ) (hab : a < b) (hsupport : tsupport φ.val ⊆ cubicalOuterCube a b)
    (N : ℕ) (hN : 0 < N) :
    ‖CompactSchwartzTest.toLp 2 φ -
      cubicalAverages a b N hab hN (CompactSchwartzTest.toLp 2 φ)‖ ^ 2 ≤
      (3 / 2 : ℝ) * cubicalMesh a b N ^ 2 * ‖compactTestToSobolev 1 φ‖ ^ 2 := by
  let u := CompactSchwartzTest.toLp 2 φ
  let v := cubicalAverages a b N hab hN u
  have he : ‖u - v‖ ^ 2 = ∫ x : E, ‖u x - v x‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [Pi.sub_apply] at hx
    rw [hx]
  have hz : ∀ᵐ x : E ∂volume, x ∉ cubicalOuterCube a b → ‖u x - v x‖ ^ 2 = 0 := by
    filter_upwards [CompactSchwartzTest.toLp_ae 2 φ, cubicalAverages_ae_outside a b N hab hN u]
      with x hx hv
    intro hout
    have hφ : φ.val x = 0 := by
      exact image_eq_zero_of_notMem_tsupport (fun ht => hout (hsupport ht))
    change ‖u x - v x‖ ^ 2 = 0
    rw [hx, hφ, hv hout]
    simp only [sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [he, ← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  have hb := cubicalAverages_approximation_sq (compactTestToSobolev 1 φ) a b N hab hN
  rw [compactTestToSobolev_zeroth] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (cubicalOuterCube_gradient_energy_le a b (compactTestToSobolev 1 φ))
    (mul_nonneg (by norm_num) (sq_nonneg _)))

private lemma compactTest_cubical_tendsto (φ : CompactSchwartzTest)
    (a b : ℝ) (hab : a < b) (hsupport : tsupport φ.val ⊆ cubicalOuterCube a b) :
    Tendsto (fun n : ℕ => cubicalAverages a b (n + 1) hab (by omega)
      (CompactSchwartzTest.toLp 2 φ)) atTop (𝓝 (CompactSchwartzTest.toLp 2 φ)) := by
  have hm : Tendsto (fun n : ℕ => cubicalMesh a b (n + 1)) atTop (𝓝 0) := by
    simpa only [cubicalMesh, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
  have hb := ((hm.pow 2).const_mul (3 / 2 : ℝ)).mul_const (‖compactTestToSobolev 1 φ‖ ^ 2)
  have ht : Tendsto (fun n : ℕ => ‖CompactSchwartzTest.toLp 2 φ -
      cubicalAverages a b (n + 1) hab (by omega) (CompactSchwartzTest.toLp 2 φ)‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => compactTest_global_cubical_error φ a b hab hsupport
      (n + 1) (by omega)) (by simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using hb)
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, norm_sub_rev] using hn

private lemma compactTest_support_in_rational_cube (φ : CompactSchwartzTest) :
    ∃ a b : ℚ, a < b ∧ tsupport φ.val ⊆ cubicalOuterCube (a : ℝ) b := by
  obtain ⟨R, hR, hbound⟩ := φ.property.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hp : (0 : ℝ) < N := hR.trans hN
  refine ⟨-(N : ℚ), N, by exact_mod_cast (show -(N : ℝ) < N by linarith), ?_⟩
  intro x hx j
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hn : ‖x‖ < N := (hbound x hx).trans_lt hN
  change x j ∈ Ico (-(N : ℝ)) N
  exact ⟨by linarith [(abs_le.mp hj).1], by linarith [(abs_le.mp hj).2]⟩

private lemma realPart_compactTest_mem_closure (φ : CompactSchwartzTest) :
    fieldRealPart (CompactSchwartzTest.toLp 2 φ) ∈
      (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure := by
  obtain ⟨a, b, hab, hsupport⟩ := compactTest_support_in_rational_cube φ
  apply (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).isClosed_topologicalClosure.mem_of_tendsto
    (fieldRealPart.continuous.tendsto _ |>.comp
      (compactTest_cubical_tendsto φ (a : ℝ) b (by exact_mod_cast hab) hsupport))
  exact Eventually.of_forall (fun n => Submodule.le_topologicalClosure _
    (realPart_cubicalAverages_mem_span a b hab (n + 1) (by omega) _))

/-- The prescribed rational-box indicators have dense real span in the
literal source field L²(ℝ³;ℝ). -/
theorem rationalFieldBoxIndicator_denseSpan :
    (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure = ⊤ := by
  apply top_unique
  intro f hf
  have hc : IsClosed {z : Spatial.OnePhonon |
      fieldRealPart z ∈ (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure} :=
    (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).isClosed_topologicalClosure.preimage
      fieldRealPart.continuous
  have hm : fieldRealPart (hessianRealFieldInclusion f) ∈
      (Submodule.span ℝ (Set.range rationalFieldBoxIndicator)).topologicalClosure :=
    (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).induction_on
      (hessianRealFieldInclusion f) hc realPart_compactTest_mem_closure
  rwa [fieldRealPart_inclusion] at hm

end Spatial.Analysis
