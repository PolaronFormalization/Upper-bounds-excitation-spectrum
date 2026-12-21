import ExcitationUpperBound.Trial.Electron.ElectronSobolevLocalization
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCompactCore

/-! Uniform profile bounds and continuity of the original localized physical
H¹ state at every center, including its genuine weak derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
namespace Spatial.Analysis

/-- The original real derivative, with its exact complex scalar embedding. -/
theorem electronLocalization_complex_coordinateDerivative (L : ℝ) (y x : Spatial.EuclideanSpace3)
    (j : Fin 3) :
    coordinateCoefficientDerivative (fun z => (electronLocalizationCoefficient L y z:ℂ)) j x =
      (electronLocalizationCoefficientDerivative L j y x:ℂ) := by
  have hr : HasFDerivAt (electronLocalizationCoefficient L y)
      (fderiv ℝ (electronLocalizationCoefficient L y) x) x :=
    ((electronLocalizationCoefficient_contDiff L y).differentiable (by simp) x).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hr
  change fderiv ℝ (fun z => (electronLocalizationCoefficient L y z:ℂ)) x (momentumAxis j) = _
  change fderiv ℝ (Complex.ofRealCLM ∘ electronLocalizationCoefficient L y) x (momentumAxis j) = _
  rw [hc.fderiv]
  change (fderiv ℝ (electronLocalizationCoefficient L y) x (momentumAxis j):ℂ) = _
  rw [electronLocalizationCoefficient_fderiv]

private theorem continuous_localization_complex_derivative (L : ℝ) (j : Fin 3) :
    Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      coordinateCoefficientDerivative (fun z => (electronLocalizationCoefficient L p.1 z:ℂ)) j p.2) := by
  simp_rw [electronLocalization_complex_coordinateDerivative]
  apply Complex.continuous_ofReal.comp
  unfold electronLocalizationCoefficientDerivative
  have ha : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      L⁻¹ • (p.2-p.1)) := by fun_prop
  exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp ha)

/-- The same bounds hold at all centers, for the profile and each first derivative. -/
theorem exists_electronLocalization_graph_bounds (L : ℝ) :
    ∃ C : ℝ, ∃ D : Fin 3 → ℝ, 0 ≤ C ∧ (∀ j, 0 ≤ D j) ∧
      (∀ y x : Spatial.EuclideanSpace3, ‖(electronLocalizationCoefficient L y x:ℂ)‖ ≤ C) ∧
      (∀ j : Fin 3, ∀ y x : Spatial.EuclideanSpace3,
        ‖coordinateCoefficientDerivative (fun z => (electronLocalizationCoefficient L y z:ℂ)) j x‖ ≤ D j) := by
  obtain ⟨C,hC0,hC⟩ := exists_electronLocalizationProfile_bound
  have hK (j : Fin 3) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Spatial.EuclideanSpace3,
      |electronLocalizationProfileDerivative j x| ≤ K := by
    obtain ⟨B,hB⟩ := (electronLocalizationProfileDerivative_hasCompactSupport j).exists_bound_of_continuous
      (electronLocalizationProfileDerivative_continuous j)
    refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
    have hx : |electronLocalizationProfileDerivative j x| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB x
    exact hx.trans (le_max_left _ _)
  choose K hK0 hK using hK
  refine ⟨|dilationAmplitude L| * C,fun j => |dilationAmplitude L*L⁻¹| * K j,
    mul_nonneg (abs_nonneg _) hC0,fun j => mul_nonneg (abs_nonneg _) (hK0 j),?_,?_⟩
  · intro y x
    rw [Complex.norm_real,Real.norm_eq_abs,electronLocalizationCoefficient,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · intro j y x
    rw [electronLocalization_complex_coordinateDerivative,Complex.norm_real,Real.norm_eq_abs,
      electronLocalizationCoefficientDerivative,abs_mul]
    exact mul_le_mul_of_nonneg_left (hK j _) (abs_nonneg _)

open Spatial.Bosons

/-- The localized original electron–phonon vector is continuous at every center
in the actual complete electron H¹ graph, with its exact product derivatives. -/
theorem exists_continuous_localized_electronGraph (L : ℝ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    ∃ H : Spatial.EuclideanSpace3 → ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace,
      Continuous H ∧ ∀ y,
        (H y).val (SobolevMultiIndex.zero 1) = electronLocalization L y (G.val (SobolevMultiIndex.zero 1)) ∧
        ∀ j : Fin 3, (H y).val (sobolevFirstIndex j) =ᵐ[volume]
          (fun x => (electronLocalizationCoefficient L y x:ℂ) • G.val (sobolevFirstIndex j) x +
            (electronLocalizationCoefficientDerivative L j y x:ℂ) • G.val (SobolevMultiIndex.zero 1) x) := by
  obtain ⟨C,D,hC0,hD0,hC,hD⟩ := exists_electronLocalization_graph_bounds L
  let b (y x : Spatial.EuclideanSpace3) : ℂ := electronLocalizationCoefficient L y x
  have hb (y) : ContDiff ℝ ∞ (b y) :=
    Complex.ofRealCLM.contDiff.comp (electronLocalizationCoefficient_contDiff L y)
  let H (y : Spatial.EuclideanSpace3) := residualElectronSobolevMultiplication (b y) (hb y)
    (Eventually.of_forall (hC y)) (fun j => Eventually.of_forall (hD j y)) G
  have hcont : Continuous H := continuous_residualElectronSobolevMultiplication_family b hb
    (Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L))
    (continuous_localization_complex_derivative L) hC0 hD0 hC hD G
  refine ⟨H,hcont,fun y => ⟨?_,fun j => ?_⟩⟩
  · change residualElectronFirstCoordinates _ _ (SobolevMultiIndex.zero 1) = _
    rw [residualElectronFirstCoordinates_zero]
    apply Lp.ext
    filter_upwards [boundedMultiplier_ae (b y) (hb y).continuous.measurable
      (Eventually.of_forall (hC y)) (G.val (SobolevMultiIndex.zero 1)),
      electronLocalization_ae L y (G.val (SobolevMultiIndex.zero 1))] with x hm hl
    exact hm.symm.trans hl.symm
  · change residualElectronFirstCoordinates _ _ (sobolevFirstIndex j) =ᵐ[volume] _
    rw [residualElectronFirstCoordinates_first]
    filter_upwards [Lp.coeFn_add
      (boundedMultiplier (b y) (hb y).continuous.measurable (Eventually.of_forall (hC y))
        (G.val (sobolevFirstIndex j)))
      (boundedMultiplier (coordinateCoefficientDerivative (b y) j)
        (contDiff_coordinateCoefficientDerivative (b y) (hb y) j).continuous.measurable
        (Eventually.of_forall (hD j y)) (G.val (SobolevMultiIndex.zero 1))),
      boundedMultiplier_ae (b y) (hb y).continuous.measurable (Eventually.of_forall (hC y))
        (G.val (sobolevFirstIndex j)),
      boundedMultiplier_ae (coordinateCoefficientDerivative (b y) j)
        (contDiff_coordinateCoefficientDerivative (b y) (hb y) j).continuous.measurable
        (Eventually.of_forall (hD j y)) (G.val (SobolevMultiIndex.zero 1))] with x ha hm hd
    rw [ha,Pi.add_apply,← hm,← hd]
    rw [electronLocalization_complex_coordinateDerivative]

end Spatial.Analysis
