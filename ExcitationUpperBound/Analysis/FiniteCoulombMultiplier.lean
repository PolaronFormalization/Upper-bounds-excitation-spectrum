import ExcitationUpperBound.Analysis.CompactDifferentiableSobolev
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation
import ExcitationUpperBound.Analysis.WeakCoordinateProductRule

/-! The finite-regularity testing bridge needed for the Coulomb bootstrap.
Weak coordinate equations extend to compact C¹ test functions. Consequently
a C¹ coefficient with bounded value and chosen derivative obeys the genuine
represented weak product rule. Repeated finite-order assembly is subsequent. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- No smoothness beyond C¹ is required in this extension of weak testing. -/
theorem weak_coordinate_identity_compact_c1 (j : Fin 3) (u v : Spatial.OnePhonon)
    (hweak : ∀ φ : CompactSchwartzTest, ⟪CompactSchwartzTest.toLp 2 φ, v⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ)
    {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ⟪(compactDifferentiable_memLp_two hf hs).toLp f, v⟫_ℂ =
      -⟪(compactDifferentiable_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (momentumAxis j)), u⟫_ℂ := by
  let Ψ := compactDifferentiableToSobolev hf hs
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 Ψ
  have hzero := ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous.tendsto Ψ).comp ht
  have hfirst := ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).continuous.tendsto Ψ).comp ht
  change Tendsto (fun n => (compactTestToSobolev 1 (φ n)).val (SobolevMultiIndex.zero 1)) atTop
    (𝓝 (Ψ.val (SobolevMultiIndex.zero 1))) at hzero
  change Tendsto (fun n => (compactTestToSobolev 1 (φ n)).val (sobolevFirstIndex j)) atTop
    (𝓝 (Ψ.val (sobolevFirstIndex j))) at hfirst
  simp only [compactTestToSobolev_zeroth, Ψ, compactDifferentiableToSobolev_zeroth] at hzero
  simp only [compactTestToSobolev_first_coordinate, Ψ, compactDifferentiableToSobolev_first] at hfirst
  have hl := hzero.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have hr := (hfirst.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))).neg
  have he : (fun n => ⟪CompactSchwartzTest.toLp 2 (φ n), v⟫_ℂ) =ᶠ[atTop]
      (fun n => -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ n)), u⟫_ℂ) :=
    Eventually.of_forall fun n => hweak (φ n)
  exact tendsto_nhds_unique (hl.congr' he) hr

private lemma bounded_star_bound {b : E → ℂ} {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖b x‖ ≤ C) : ∀ᵐ x ∂volume, ‖star (b x)‖ ≤ C := by
  filter_upwards [hC] with x hx
  simpa only [norm_star] using hx

private lemma inner_bounded_star (b : E → ℂ) (hb : Measurable b) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖b x‖ ≤ C) (φ u : Spatial.OnePhonon) :
    ⟪boundedMultiplier (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb) (bounded_star_bound hC) φ, u⟫_ℂ =
      ⟪φ, boundedMultiplier b hb hC u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_ae (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb) (bounded_star_bound hC) φ,
    boundedMultiplier_ae b hb hC u] with x hs hv
  rw [← hs, ← hv]
  simp [inner_smul_left, inner_smul_right] <;> ring

/-- The represented product identity with exactly C¹ coefficient regularity.
This removes the infinite-smoothness prerequisite of the older test adapter. -/
theorem weak_coordinate_product_rule_c1 (j : Fin 3) (b : E → ℂ)
    (hb : ContDiff ℝ 1 b) {C D : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖b x‖ ≤ C)
    (hD : ∀ᵐ x ∂volume, ‖coordinateCoefficientDerivative b j x‖ ≤ D)
    (u v : Spatial.OnePhonon)
    (hweak : ∀ φ : CompactSchwartzTest, ⟪CompactSchwartzTest.toLp 2 φ, v⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ) :
    ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ,
        boundedMultiplier b hb.continuous.measurable hC v +
          boundedMultiplier (coordinateCoefficientDerivative b j)
            ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).measurable hD u⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
        boundedMultiplier b hb.continuous.measurable hC u⟫_ℂ := by
  intro φ
  let db := coordinateCoefficientDerivative b j
  have hdb : Measurable db := ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  let B : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := boundedMultiplier b hb.continuous.measurable hC
  let Bs : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := boundedMultiplier (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb.continuous.measurable) (bounded_star_bound hC)
  let Ds : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := boundedMultiplier (fun x => star (db x)) (Complex.conjCLE.continuous.measurable.comp hdb) (bounded_star_bound hD)
  let ψ : E → ℂ := fun x => star (b x) * φ.val x
  have hstar : ContDiff ℝ 1 (fun x => star (b x)) := Complex.conjCLE.contDiff.comp hb
  have hψ : ContDiff ℝ 1 ψ := hstar.mul (φ.val.smooth 1)
  have hsψ : HasCompactSupport ψ := φ.property.mul_left
  have hdψ (x : E) : fderiv ℝ ψ x (momentumAxis j) =
      star (db x) * φ.val x + star (b x) * (CompactSchwartzTest.coordinateDerivative j φ).val x := by
    have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
    have hφ' : DifferentiableAt ℝ φ.val x := φ.val.differentiableAt
    have hd := hb'.hasFDerivAt.star.mul hφ'.hasFDerivAt
    have he := congrArg (fun T : E →L[ℝ] ℂ => T (momentumAxis j)) hd.fderiv
    change fderiv ℝ ψ x (momentumAxis j) =
      star (b x) * fderiv ℝ φ.val x (momentumAxis j) +
        φ.val x * star (fderiv ℝ b x (momentumAxis j)) at he
    rw [he]
    change _ = star (fderiv ℝ b x (momentumAxis j)) * φ.val x +
      star (b x) * fderiv ℝ φ.val x (momentumAxis j)
    ring
  have he0 : (compactDifferentiable_memLp_two hψ hsψ).toLp ψ = Bs (CompactSchwartzTest.toLp 2 φ) := by
    apply Lp.ext
    filter_upwards [(compactDifferentiable_memLp_two hψ hsψ).coeFn_toLp,
      CompactSchwartzTest.toLp_ae 2 φ,
      boundedMultiplier_ae (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb.continuous.measurable)
        (bounded_star_bound hC) (CompactSchwartzTest.toLp 2 φ)] with x hψx hφx hbx
    change star (b x) * CompactSchwartzTest.toLp 2 φ x = Bs (CompactSchwartzTest.toLp 2 φ) x at hbx
    change _ = Bs (CompactSchwartzTest.toLp 2 φ) x
    exact hψx.trans ((congrArg (fun z : ℂ => star (b x) * z) hφx).symm.trans hbx)
  have he1 : (compactDifferentiable_coordinate_memLp_two hψ hsψ j).toLp
      (fun x => fderiv ℝ ψ x (momentumAxis j)) =
        Ds (CompactSchwartzTest.toLp 2 φ) +
          Bs (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) := by
    apply Lp.ext
    filter_upwards [(compactDifferentiable_coordinate_memLp_two hψ hsψ j).coeFn_toLp,
      CompactSchwartzTest.toLp_ae 2 φ,
      CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ),
      boundedMultiplier_ae (fun x => star (db x)) (Complex.conjCLE.continuous.measurable.comp hdb) (bounded_star_bound hD) (CompactSchwartzTest.toLp 2 φ),
      boundedMultiplier_ae (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb.continuous.measurable) (bounded_star_bound hC)
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
      Lp.coeFn_add (Ds (CompactSchwartzTest.toLp 2 φ))
        (Bs (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)))]
      with x hd hφx hdφx hdx hbx hadd
    change star (db x) * CompactSchwartzTest.toLp 2 φ x = Ds (CompactSchwartzTest.toLp 2 φ) x at hdx
    change star (b x) * CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ) x =
      Bs (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) x at hbx
    simp only [Pi.add_apply] at hadd
    rw [hd, hdψ, hadd, ← hdx, ← hbx, hφx, hdφx]
  have hi := weak_coordinate_identity_compact_c1 j u v hweak hψ hsψ
  rw [he0, he1, inner_add_left] at hi
  dsimp only [Bs, Ds] at hi
  rw [inner_bounded_star b hb.continuous.measurable hC,
    inner_bounded_star db hdb hD, inner_bounded_star b hb.continuous.measurable hC] at hi
  change ⟪CompactSchwartzTest.toLp 2 φ, B v⟫_ℂ =
    -(⟪CompactSchwartzTest.toLp 2 φ, boundedMultiplier db hdb hD u⟫_ℂ +
      ⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), B u⟫_ℂ) at hi
  change ⟪CompactSchwartzTest.toLp 2 φ, B v + boundedMultiplier db hdb hD u⟫_ℂ =
    -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), B u⟫_ℂ
  rw [inner_add_right, hi]
  ring

end Spatial.Analysis
