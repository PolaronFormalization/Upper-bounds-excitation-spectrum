import ExcitationUpperBound.Fiber.PhysicalElectronSobolevGraph
import ExcitationUpperBound.Analysis.WeakCoordinateProductRule

/-! Vector electron localization by the existing scalar weak product rule.
Residual testing commutes with the same scalar multiplier on the actual L² classes. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

private theorem residualElectronCoefficient_multiplier (r : R)
    (b : Spatial.EuclideanSpace3 → ℂ) (hb : Measurable b) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    residualElectronBasisCoefficient r (boundedMultiplier b hb hC U) =
      boundedMultiplier b hb hC (residualElectronBasisCoefficient r U) := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ r).coeFn_compLpL (boundedMultiplier b hb hC U),
    boundedMultiplier_ae b hb hC U,
    boundedMultiplier_ae b hb hC (residualElectronBasisCoefficient r U),
    (innerSL ℂ r).coeFn_compLpL U] with x ho hu hm hc
  change residualElectronBasisCoefficient r (boundedMultiplier b hb hC U) x = ⟪r,boundedMultiplier b hb hC U x⟫_ℂ at ho
  change residualElectronBasisCoefficient r U x = ⟪r,U x⟫_ℂ at hc
  rw [ho,← hu,← hm,hc,inner_smul_right,smul_eq_mul]

/-- The existing scalar product rule, tested against an arbitrary residual vector. -/
theorem residualElectron_weak_product_rule (j : Fin 3) (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) {C D : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (hD : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖coordinateCoefficientDerivative b j x‖ ≤ D)
    (U V : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hweak : ∀ (φ : CompactSchwartzTest) (r : R),
      ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),V⟫_ℂ =
        -⟪residualElectronBasisLift r
          (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),U⟫_ℂ) :
    ∀ (φ : CompactSchwartzTest) (r : R),
      ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
        boundedMultiplier b hb.continuous.measurable hC V +
          boundedMultiplier (coordinateCoefficientDerivative b j)
            (contDiff_coordinateCoefficientDerivative b hb j).continuous.measurable hD U⟫_ℂ =
      -⟪residualElectronBasisLift r
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
        boundedMultiplier b hb.continuous.measurable hC U⟫_ℂ := by
  intro φ r
  have hscalar : ∀ ψ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 ψ,residualElectronBasisCoefficient r V⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j ψ),
          residualElectronBasisCoefficient r U⟫_ℂ := by
    intro ψ
    simpa only [← residualElectronBasisCoefficient_pairing] using hweak ψ r
  have h := weak_coordinate_product_rule j b hb hC hD
    (residualElectronBasisCoefficient r U) (residualElectronBasisCoefficient r V) hscalar φ
  simp_rw [residualElectronBasisCoefficient_pairing,map_add,
    residualElectronCoefficient_multiplier]
  exact h

/-- The value and three weak derivatives define exactly the physical H¹ graph. -/
theorem residualElectronFirstCoordinates_mem_of_weak
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hD : ∀ (j : Fin 3) (φ : CompactSchwartzTest) (r : R),
      ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),D j⟫_ℂ =
        -⟪residualElectronBasisLift r
          (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),U⟫_ℂ) :
    residualElectronFirstCoordinates U D ∈ residualElectronSobolevGraph R := by
  apply (mem_residualElectronSobolevGraph _).mpr
  intro β φ r
  obtain ⟨o,rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
      change ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
        residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1)⟫_ℂ =
        (-1:ℂ)^(SobolevMultiIndex.zero 1).degree * ⟪residualElectronBasisLift r
          (CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ)),
          residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1)⟫_ℂ
      rw [sobolevTestDerivative_zero]
      simp [SobolevMultiIndex.degree,SobolevMultiIndex.zero]
  | some j =>
      change ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
        residualElectronFirstCoordinates U D (sobolevFirstIndex j)⟫_ℂ =
        (-1:ℂ)^(sobolevFirstIndex j).degree * ⟪residualElectronBasisLift r
          (CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex j) φ)),
          residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1)⟫_ℂ
      rw [residualElectronFirstCoordinates_first,residualElectronFirstCoordinates_zero,sobolevTestDerivative_firstIndex]
      have hd : (sobolevFirstIndex j).degree = 1 := by
        unfold sobolevFirstIndex
        rw [SobolevMultiIndex.degree_increment]
        simp [SobolevMultiIndex.degree,SobolevMultiIndex.zero]
      simpa only [hd,pow_one,neg_one_mul] using hD j φ r

private theorem firstIndex_degree (j : Fin 3) : (sobolevFirstIndex j).degree = 1 := by
  unfold sobolevFirstIndex
  rw [SobolevMultiIndex.degree_increment]
  simp [SobolevMultiIndex.degree,SobolevMultiIndex.zero]

theorem residualElectronSobolev_first_identity (G : ResidualElectronSobolevSpace R)
    (j : Fin 3) (φ : CompactSchwartzTest) (r : R) :
    ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),G.val (sobolevFirstIndex j)⟫_ℂ =
      -⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
        G.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  have h := (mem_residualElectronSobolevGraph G.val).mp G.property (sobolevFirstIndex j) φ r
  simpa only [sobolevTestDerivative_firstIndex,firstIndex_degree,pow_one,neg_one_mul] using h

/-- Multiplication by a bounded smooth coefficient on the actual physical H¹
space, with the already verified weak product formula in all three directions. -/
def residualElectronSobolevMultiplication (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) {C : ℝ} {D : Fin 3 → ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (hD : ∀ j : Fin 3, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖coordinateCoefficientDerivative b j x‖ ≤ D j)
    (G : ResidualElectronSobolevSpace R) : ResidualElectronSobolevSpace R :=
  ⟨residualElectronFirstCoordinates
    (boundedMultiplier b hb.continuous.measurable hC (G.val (SobolevMultiIndex.zero 1)))
    (fun j => boundedMultiplier b hb.continuous.measurable hC (G.val (sobolevFirstIndex j)) +
      boundedMultiplier (coordinateCoefficientDerivative b j)
        (contDiff_coordinateCoefficientDerivative b hb j).continuous.measurable (hD j)
        (G.val (SobolevMultiIndex.zero 1))),
    residualElectronFirstCoordinates_mem_of_weak _ _ (fun j =>
      residualElectron_weak_product_rule j b hb hC (hD j) _ _
        (fun φ r => residualElectronSobolev_first_identity G j φ r))⟩

/-- Parameter continuity for the two uniformly bounded localization
multipliers (profile and its derivative), directly in the required L² norm. -/
theorem continuous_electron_boundedMultiplier_parameter
    (b : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 → ℂ)
    (hb : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => b p.1 p.2))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y x, ‖b y x‖ ≤ C)
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y => boundedMultiplier (b y)
      (hb.comp (continuous_const.prodMk continuous_id)).measurable
      (Eventually.of_forall (hC y)) U) := by
  let B (y : Spatial.EuclideanSpace3) : Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
    boundedMultiplier (b y) (hb.comp (continuous_const.prodMk continuous_id)).measurable
      (Eventually.of_forall (hC y)) U
  apply continuous_iff_continuousAt.mpr
  intro y₀
  change Tendsto B (𝓝 y₀) (𝓝 (B y₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f (y x : Spatial.EuclideanSpace3) : ℝ := ‖b y x • U x - b y₀ x • U x‖^2
  have hbm (y) : AEStronglyMeasurable (fun x => b y x) volume :=
    (hb.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hf (y) : AEStronglyMeasurable (f y) volume :=
    (((hbm y).smul (Lp.memLp U).aestronglyMeasurable).sub
      ((hbm y₀).smul (Lp.memLp U).aestronglyMeasurable)).norm.pow 2
  have hbnd (y) : ∀ᵐ x ∂volume, ‖f y x‖ ≤ (2*C)^2*‖U x‖^2 := by
    filter_upwards [] with x
    have h : ‖b y x • U x-b y₀ x • U x‖ ≤ 2*C*‖U x‖ := by
      have ht := norm_sub_le (b y x • U x) (b y₀ x • U x)
      simp only [norm_smul] at ht
      nlinarith [mul_le_mul_of_nonneg_right (hC y x) (norm_nonneg (U x)),
        mul_le_mul_of_nonneg_right (hC y₀ x) (norm_nonneg (U x))]
    change ‖‖b y x • U x-b y₀ x • U x‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun y => f y x) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    filter_upwards [] with x
    have ht : Tendsto (fun y => b y x • U x) (𝓝 y₀) (𝓝 (b y₀ x • U x)) :=
      ((hb.comp (continuous_id.prodMk continuous_const)).continuousAt).smul_const (U x)
    have hc : Tendsto (fun _ : Spatial.EuclideanSpace3 => b y₀ x • U x)
        (𝓝 y₀) (𝓝 (b y₀ x • U x)) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (ht.sub hc).norm.pow 2
  have hint := tendsto_integral_filter_of_dominated_convergence (fun x => (2*C)^2*‖U x‖^2)
    (Eventually.of_forall hf) (Eventually.of_forall hbnd)
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)).const_mul ((2*C)^2)) hlim
  have he (y) : ‖B y-B y₀‖^2 = ∫ x, f y x ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (B y) (B y₀),
      boundedMultiplier_ae (b y) (hb.comp (continuous_const.prodMk continuous_id)).measurable
        (Eventually.of_forall (hC y)) U,
      boundedMultiplier_ae (b y₀) (hb.comp (continuous_const.prodMk continuous_id)).measurable
        (Eventually.of_forall (hC y₀)) U] with x hs hy h₀
    change (B y-B y₀) x = B y x - B y₀ x at hs
    change b y x • U x = B y x at hy
    change b y₀ x • U x = B y₀ x at h₀
    rw [hs,← hy,← h₀]
  have hs : Tendsto (fun y => ‖B y-B y₀‖^2) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    simpa only [he,integral_zero] using hint
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs.sqrt

/-- Continuity in the actual four-component graph follows from the two
bounded multiplier families, without an inverse-coordinate construction. -/
theorem continuous_residualElectronSobolevMultiplication_family
    (b : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 → ℂ)
    (hb : ∀ y, ContDiff ℝ ∞ (b y))
    (hjoint : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => b p.1 p.2))
    (hderiv : ∀ j : Fin 3, Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      coordinateCoefficientDerivative (b p.1) j p.2))
    {C : ℝ} {D : Fin 3 → ℝ} (hC0 : 0 ≤ C) (hD0 : ∀ j, 0 ≤ D j)
    (hC : ∀ y x, ‖b y x‖ ≤ C)
    (hD : ∀ j y x, ‖coordinateCoefficientDerivative (b y) j x‖ ≤ D j)
    (G : ResidualElectronSobolevSpace R) :
    Continuous (fun y => residualElectronSobolevMultiplication (b y) (hb y)
      (Eventually.of_forall (hC y)) (fun j => Eventually.of_forall (hD j y)) G) := by
  let M (y : Spatial.EuclideanSpace3) := residualElectronSobolevMultiplication (b y) (hb y)
    (Eventually.of_forall (hC y)) (fun j => Eventually.of_forall (hD j y)) G
  have hzero : Continuous (fun y => (M y).val (SobolevMultiIndex.zero 1)) := by
    simp only [M,residualElectronSobolevMultiplication,residualElectronFirstCoordinates_zero]
    exact continuous_electron_boundedMultiplier_parameter b hjoint hC0 hC _
  have hfirst (j : Fin 3) : Continuous (fun y => (M y).val (sobolevFirstIndex j)) := by
    simp only [M,residualElectronSobolevMultiplication,residualElectronFirstCoordinates_first]
    exact (continuous_electron_boundedMultiplier_parameter b hjoint hC0 hC _).add
      (continuous_electron_boundedMultiplier_parameter
        (fun y x => coordinateCoefficientDerivative (b y) j x) (hderiv j) (hD0 j) (hD j) _)
  have hcomp (β : SobolevMultiIndex 1) : Continuous (fun y => (M y).val β) := by
    obtain ⟨o,rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
    cases o with
    | none => exact hzero
    | some j => exact hfirst j
  have hall : Continuous (fun y => (M y).val) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hcomp)
  exact hall.subtype_mk _

end Spatial.Analysis
