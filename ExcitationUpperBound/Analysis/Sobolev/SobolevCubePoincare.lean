import ExcitationUpperBound.Analysis.Localization.CubePoincare
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation
import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding
import ExcitationUpperBound.Analysis.FiniteLpRestriction
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The cube Poincaré estimate on the existing weak H¹ graph. The ordinary
cube average and all weak derivatives use the actual canonical L² representatives.
The passage from compact tests uses continuity on that graph, not a new density
or representative assumption. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

private lemma restricted_norm_sq_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (v : Lp ℂ 2 μ) {u : α → ℂ} (hu : v =ᵐ[μ] u) :
    ‖v‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm

/-- The exact source estimate for the actual zeroth and first weak coordinates. -/
theorem sobolev_cube_poincare (g : SobolevWeakSpace 1)
    (a b : ℝ) (hab : a < b) :
    (∫ x in coordinateCube a b,
      ‖g.val (SobolevMultiIndex.zero 1) x -
        ((volume : Measure Spatial.EuclideanSpace3).real (coordinateCube a b))⁻¹ •
          (∫ y in coordinateCube a b, g.val (SobolevMultiIndex.zero 1) y)‖ ^ 2) ≤
      (3 / 2 : ℝ) * (b - a) ^ 2 * (∫ x in coordinateCube a b,
        ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2) := by
  classical
  let C := coordinateCube a b
  let μ : Measure Spatial.EuclideanSpace3 := volume.restrict C
  letI : IsFiniteMeasure μ := isFiniteMeasure_coordinateCube a b hab.le
  let R := LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 C
  let A := Lp.finiteSetIntegralCLM (volume : Measure Spatial.EuclideanSpace3) 2
    (by norm_num) C
  let Z : Spatial.OnePhonon →L[ℂ] Lp ℂ 2 μ :=
    R - (Lp.constL 2 μ ℂ).comp
      (((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A)
  have hZ (v : Spatial.OnePhonon) :
      Z v =ᵐ[μ] fun x => v x -
        ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • (∫ y in C, v y) := by
    have hr := LpToLpRestrictCLM_coeFn ℂ C v
    have hc := Lp.coeFn_const 2 μ
      (((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A v)
    have hs := Lp.coeFn_sub (R v) (Lp.const 2 μ
      (((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A v))
    filter_upwards [hr, hc, hs] with x hr hc hs
    change (R v - Lp.const 2 μ
      (((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A v)) x = _
    rw [hs]
    change (R v) x - (Lp.const 2 μ
      (((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A v)) x = _
    change (R v) x = v x at hr
    change (Lp.const 2 μ
      (((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A v)) x =
        ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • A v at hc
    rw [hr, hc, Lp.finiteSetIntegralCLM_apply]
  let Q (v : SobolevWeakSpace 1) : ℝ :=
    ‖Z (v.val (SobolevMultiIndex.zero 1))‖ ^ 2
  let G (v : SobolevWeakSpace 1) : ℝ :=
    ∑ j : Fin 3, ‖R (v.val (sobolevFirstIndex j))‖ ^ 2
  have hQ : Continuous Q :=
    ((Z.continuous.comp (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous).norm.pow 2)
  have hG : Continuous G := continuous_finsetSum _ (fun j _ =>
    ((R.continuous.comp (sobolevCoordinateCLM 1 (sobolevFirstIndex j)).continuous).norm.pow 2))
  have hQeq (v : SobolevWeakSpace 1) : Q v =
      ∫ x in C, ‖v.val (SobolevMultiIndex.zero 1) x -
        ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ •
          (∫ y in C, v.val (SobolevMultiIndex.zero 1) y)‖ ^ 2 :=
    restricted_norm_sq_eq_integral _ (hZ _)
  have hGeq (v : SobolevWeakSpace 1) : G v =
      ∫ x in C, ∑ j : Fin 3, ‖v.val (sobolevFirstIndex j) x‖ ^ 2 := by
    have hi (j : Fin 3) : Integrable (fun x => ‖v.val (sobolevFirstIndex j) x‖ ^ 2) μ := by
      have hm : MemLp (v.val (sobolevFirstIndex j)) 2 μ :=
        (Lp.memLp _).mono_measure Measure.restrict_le_self
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    exact restricted_norm_sq_eq_integral _ (LpToLpRestrictCLM_coeFn ℂ C _)
  have htest (φ : CompactSchwartzTest) :
      Q (compactTestToSobolev 1 φ) ≤ (3 / 2 : ℝ) * (b - a)^2 * G (compactTestToSobolev 1 φ) := by
    rw [hQeq, hGeq]
    have hzero := CompactSchwartzTest.toLp_ae 2 φ
    have hfirst (j : Fin 3) := CompactSchwartzTest.toLp_ae 2
      (CompactSchwartzTest.coordinateDerivative j φ)
    simp only [compactTestToSobolev_zeroth, compactTestToSobolev_first_coordinate]
    have hz : ∀ᵐ x ∂μ, CompactSchwartzTest.toLp 2 φ x = φ.val x :=
      ae_restrict_of_ae hzero
    have hd : ∀ᵐ x ∂μ, ∀ j : Fin 3,
        CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ) x =
          fderiv ℝ φ.val x (momentumAxis j) := by
      rw [ae_all_iff]
      intro j
      exact ae_restrict_of_ae (hfirst j)
    have hmean : (∫ y in C, CompactSchwartzTest.toLp 2 φ y) = ∫ y in C, φ.val y :=
      integral_congr_ae hz
    rw [hmean]
    have hl : (∫ x in C, ‖CompactSchwartzTest.toLp 2 φ x -
        ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • (∫ y in C, φ.val y)‖^2) =
        ∫ x in C, ‖φ.val x -
          ((volume : Measure Spatial.EuclideanSpace3).real C)⁻¹ • (∫ y in C, φ.val y)‖^2 := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      rw [hx]
    have hr : (∫ x in C, ∑ j : Fin 3,
        ‖CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ) x‖^2) =
        ∫ x in C, ∑ j : Fin 3, ‖fderiv ℝ φ.val x (momentumAxis j)‖^2 := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      simp_rw [hx]
    rw [hl, hr]
    exact cube_poincare_compactTest φ a b hab
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 g
  have hlimQ := (hQ.tendsto g).comp ht
  have hlimG : Tendsto (fun n => (3 / 2 : ℝ) * (b - a)^2 *
      G (compactTestToSobolev 1 (f n))) atTop
      (𝓝 ((3 / 2 : ℝ) * (b - a)^2 * G g)) :=
    tendsto_const_nhds.mul ((hG.tendsto g).comp ht)
  have hb := le_of_tendsto_of_tendsto hlimQ hlimG
    (Eventually.of_forall (fun n => htest (f n)))
  rw [hQeq, hGeq] at hb
  exact hb

end Spatial.Analysis
