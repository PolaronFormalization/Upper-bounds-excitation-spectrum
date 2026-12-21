import ExcitationUpperBound.Analysis.CompactDifferentiableSobolev
import ExcitationUpperBound.Analysis.L2OperatorFields
import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding
import Mathlib.Analysis.Calculus.MeanValue

/-! The C¹ bounded-real-differential chain rule on the actual weak H¹ graph.
Compact-core approximation supplies classical compositions. An AE subsequence
and the verified operator-field L² theorem pass their genuine differentials
to the limit, before assembling the existing weak graph. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
namespace Spatial.Analysis

/-- A globally bounded real differential gives the actual H¹ composition and
its three genuine weak derivatives. No zero-set or lattice rule is asserted. -/
theorem exists_sobolev_smoothComposition
    (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (C : ℝ≥0) (hC : ∀ z : ℂ, ‖fderiv ℝ F z‖ ≤ C) (g : SobolevWeakSpace 1) :
    ∃ v : SobolevWeakSpace 1,
      v.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => F (g.val (SobolevMultiIndex.zero 1) x)) ∧
      ∀ j : Fin 3, v.val (sobolevFirstIndex j) =ᵐ[volume]
        (fun x => fderiv ℝ F (g.val (SobolevMultiIndex.zero 1) x)
          (g.val (sobolevFirstIndex j) x)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hFc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hLip : LipschitzWith C F := lipschitzWith_of_nnNorm_fderiv_le hFd
    (fun z => by exact_mod_cast hC z)
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 g
  have ht0 : Tendsto (fun n => CompactSchwartzTest.toLp 2 (f n)) atTop
      (𝓝 (g.val (SobolevMultiIndex.zero 1))) := by
    have h := ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous.tendsto g).comp ht
    change Tendsto (fun n => (compactTestToSobolev 1 (f n)).val (SobolevMultiIndex.zero 1))
      atTop (𝓝 (g.val (SobolevMultiIndex.zero 1))) at h
    simpa only [compactTestToSobolev_zeroth] using h
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_tendsto_ae_representatives ht0
    (fun n => (CompactSchwartzTest.toLp_ae 2 (f n)).symm)
    (Eventually.of_forall (fun _ => rfl))
  let φ := fun n => f (σ n)
  let Aₙ := fun n (x : Spatial.EuclideanSpace3) => fderiv ℝ F ((φ n).val x)
  let A := fun x : Spatial.EuclideanSpace3 =>
    fderiv ℝ F (g.val (SobolevMultiIndex.zero 1) x)
  have hAₙ (n : ℕ) : AEStronglyMeasurable (Aₙ n) volume :=
    (hFc.comp (φ n).val.continuous).aestronglyMeasurable
  have hA : AEStronglyMeasurable A volume :=
    hFc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hCₙ (n : ℕ) : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ‖Aₙ n x‖ ≤ C :=
    Eventually.of_forall (fun x => hC ((φ n).val x))
  have hCA : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, ‖A x‖ ≤ C :=
    Eventually.of_forall (fun x => hC (g.val (SobolevMultiIndex.zero 1) x))
  have hAlim : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      Tendsto (fun n => Aₙ n x) atTop (𝓝 (A x)) := by
    filter_upwards [hae] with x hx
    exact (hFc.tendsto _).comp hx
  let q := hLip.compLp hF0 (g.val (SobolevMultiIndex.zero 1))
  let qₙ := fun n => hLip.compLp hF0 (CompactSchwartzTest.toLp 2 (φ n))
  let d := fun j => l2OperatorFieldApply A hA C hCA (g.val (sobolevFirstIndex j))
  let dₙ := fun n j => l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n)
    (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ n)))
  have hq : Tendsto qₙ atTop (𝓝 q) :=
    ((hLip.continuous_compLp hF0).tendsto _).comp (ht0.comp hσ.tendsto_atTop)
  have hd (j : Fin 3) : Tendsto (fun n => dₙ n j) atTop (𝓝 (d j)) := by
    have hv : Tendsto (fun n =>
        CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ n))) atTop
        (𝓝 (g.val (sobolevFirstIndex j))) := by
      have h := ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).continuous.tendsto g).comp
        (ht.comp hσ.tendsto_atTop)
      change Tendsto (fun n => (compactTestToSobolev 1 (φ n)).val (sobolevFirstIndex j)) atTop
        (𝓝 (g.val (sobolevFirstIndex j))) at h
      simpa only [compactTestToSobolev_first_coordinate] using h
    exact tendsto_l2OperatorFieldApply Aₙ A hAₙ hA C hCₙ hCA hAlim _ _ hv
  have hFn (n : ℕ) : ContDiff ℝ 1 (fun x => F ((φ n).val x)) :=
    hF.comp ((φ n).val.smooth 1)
  have hsFn (n : ℕ) : HasCompactSupport (fun x => F ((φ n).val x)) :=
    (φ n).property.comp_left hF0
  have hqeq (n : ℕ) :
      (compactDifferentiable_memLp_two (hFn n) (hsFn n)).toLp
        (fun x => F ((φ n).val x)) = qₙ n := by
    apply Lp.ext
    filter_upwards [(compactDifferentiable_memLp_two (hFn n) (hsFn n)).coeFn_toLp,
      hLip.coeFn_compLp hF0 (CompactSchwartzTest.toLp 2 (φ n)),
      CompactSchwartzTest.toLp_ae 2 (φ n)] with x hx hq hφ
    change _ = qₙ n x
    rw [hx]
    change F ((φ n).val x) = hLip.compLp hF0 (CompactSchwartzTest.toLp 2 (φ n)) x
    rw [hq]
    change F ((φ n).val x) = F (CompactSchwartzTest.toLp 2 (φ n) x)
    rw [hφ]
  have hdeq (n : ℕ) (j : Fin 3) :
      (compactDifferentiable_coordinate_memLp_two (hFn n) (hsFn n) j).toLp
        (fun x => fderiv ℝ (fun y => F ((φ n).val y)) x (momentumAxis j)) = dₙ n j := by
    apply Lp.ext
    filter_upwards [(compactDifferentiable_coordinate_memLp_two (hFn n) (hsFn n) j).coeFn_toLp,
      l2OperatorFieldApply_ae (Aₙ n) (hAₙ n) C (hCₙ n)
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ n))),
      CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j (φ n))]
      with x hx hd hφ
    change _ = dₙ n j x
    rw [hx]
    change _ = l2OperatorFieldApply (Aₙ n) (hAₙ n) C (hCₙ n)
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ n))) x
    rw [hd]
    change fderiv ℝ (F ∘ (φ n).val) x (momentumAxis j) =
      fderiv ℝ F ((φ n).val x)
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ n)) x)
    rw [hφ, CompactSchwartzTest.coordinateDerivative_apply]
    exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j))
      (fderiv_comp (x := x) (hFd ((φ n).val x))
        (((φ n).val.smooth 1).differentiable (by simp) x))
  have hweak (j : Fin 3) (ψ : CompactSchwartzTest) :
      ⟪CompactSchwartzTest.toLp 2 ψ, d j⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j ψ), q⟫_ℂ := by
    have he (n : ℕ) : ⟪CompactSchwartzTest.toLp 2 ψ, dₙ n j⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j ψ), qₙ n⟫_ℂ := by
      have h := compactDifferentiable_weakDerivative_inner (hFn n) (hsFn n) j ψ
      rw [hqeq, hdeq] at h
      exact h
    have hl : Tendsto (fun n => ⟪CompactSchwartzTest.toLp 2 ψ, dₙ n j⟫_ℂ) atTop
        (𝓝 ⟪CompactSchwartzTest.toLp 2 ψ, d j⟫_ℂ) := tendsto_const_nhds.inner (hd j)
    have hr : Tendsto (fun n =>
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j ψ), qₙ n⟫_ℂ)
        atTop (𝓝 (-⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j ψ), q⟫_ℂ)) :=
      (tendsto_const_nhds.inner hq).neg
    have heq := funext he
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  refine ⟨sobolevOrderOneOfWeakDerivatives q d hweak, ?_, ?_⟩
  · change sobolevOrderOneCoordinates q d (SobolevMultiIndex.zero 1) =ᵐ[volume] _
    rw [sobolevOrderOneCoordinates_zero]
    exact hLip.coeFn_compLp hF0 _
  · intro j
    change sobolevOrderOneCoordinates q d (sobolevFirstIndex j) =ᵐ[volume] _
    rw [sobolevOrderOneCoordinates_first]
    exact l2OperatorFieldApply_ae A hA C hCA _

end Spatial.Analysis
