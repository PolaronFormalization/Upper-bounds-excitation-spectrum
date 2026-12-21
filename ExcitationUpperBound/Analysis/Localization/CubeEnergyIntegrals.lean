import ExcitationUpperBound.Analysis.Localization.CubeMarginalIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! The basic line-energy marginal used in `lem:v4-local-rellich`.
Resampling any selected coordinate in the actual cube contributes exactly
one interval-length factor. This module proves its integrability and the
actual compact-test derivative specialization; mixed `C × C` base maps
remain separate integrations. -/
noncomputable section
open MeasureTheory Set

namespace Spatial.Analysis

/-- Replacing the selected coordinate leaves its complementary tuple fixed. -/
lemma coordinateReplace_reconstruction (j : Fin 3) (r t : ℝ) (v : Fin 2 → ℝ) :
    coordinateReplace j ((euclideanCoordinateSplit j).symm (r, v)) t =
      (euclideanCoordinateSplit j).symm (t, v) := by
  apply WithLp.ofLp_injective 2
  apply funext
  change ∀ i : Fin 3,
    coordinateReplace j ((euclideanCoordinateSplit j).symm (r, v)) t i =
      (euclideanCoordinateSplit j).symm (t, v) i
  apply (Fin.forall_iff_succAbove (P := fun i : Fin 3 =>
    coordinateReplace j ((euclideanCoordinateSplit j).symm (r, v)) t i =
      (euclideanCoordinateSplit j).symm (t, v) i) j).mpr
  constructor
  · simp [coordinateReplace_apply]
  · intro k
    simp [coordinateReplace_apply, Fin.succAbove_ne]

/-- The exact finite-cube resampling marginal, with integrability proved by
Fubini on the already accepted selected-coordinate product measure. -/
theorem coordinateCube_resampling_integrable_integral (a b : ℝ) (hab : a ≤ b)
    (j : Fin 3) (G : Spatial.EuclideanSpace3 → ℝ)
    (hG : IntegrableOn G (coordinateCube a b) volume) :
    IntegrableOn (fun x => ∫ t in Icc a b, G (coordinateReplace j x t))
        (coordinateCube a b) volume ∧
      (∫ x in coordinateCube a b, ∫ t in Icc a b, G (coordinateReplace j x t)) =
        (b - a) * (∫ x in coordinateCube a b, G x) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let ρ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => ν)
  let H : Spatial.EuclideanSpace3 → ℝ := fun x =>
    ∫ t in Icc a b, G (coordinateReplace j x t)
  have hK : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      G ((euclideanCoordinateSplit j).symm p)) (ν.prod ρ) :=
    (integrable_coordinateCube_split_iff a b j G).mpr hG
  have heq (r : ℝ) (v : Fin 2 → ℝ) :
      H ((euclideanCoordinateSplit j).symm (r, v)) =
        ∫ t, G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t =>
      congrArg G (coordinateReplace_reconstruction j r t v))
  have hsection : Integrable (fun v => ∫ t,
      G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν) ρ := hK.integral_prod_right
  have hHp : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      H ((euclideanCoordinateSplit j).symm p)) (ν.prod ρ) := by
    apply (hsection.comp_snd ν).congr
    filter_upwards [] with p
    exact (heq p.1 p.2).symm
  have hH : IntegrableOn H (coordinateCube a b) volume :=
    (integrable_coordinateCube_split_iff a b j H).mp hHp
  have hswap : (∫ v, ∫ t,
      G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν ∂ρ) =
        ∫ t, ∫ v, G ((euclideanCoordinateSplit j).symm (t, v)) ∂ρ ∂ν :=
    (integral_integral_swap hK).symm
  have hmass : ν.real univ = b - a := by
    dsimp [ν]
    rw [measureReal_restrict_apply_univ]
    change ((volume : Measure ℝ) (Icc a b)).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  refine ⟨hH, ?_⟩
  change (∫ x in coordinateCube a b, H x) = _
  calc
    (∫ x in coordinateCube a b, H x) =
        ν.real univ * (∫ v, ∫ t, G ((euclideanCoordinateSplit j).symm (t, v)) ∂ν ∂ρ) := by
      rw [integral_coordinateCube_split a b j H hH]
      simp_rw [heq]
      rw [integral_const, smul_eq_mul]
    _ = ν.real univ * (∫ x in coordinateCube a b, G x) := by
      rw [hswap]
      congr 1
      exact (integral_coordinateCube_split a b j G hG).symm
    _ = _ := by rw [hmass]

/-- Square integrability of the actual compact-test coordinate derivative
supplies the required cube integrability directly. -/
lemma integrableOn_compactTest_coordinate_energy (φ : CompactSchwartzTest)
    (a b : ℝ) (j : Fin 3) :
    IntegrableOn (fun x => ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2)
      (coordinateCube a b) volume := by
  let ψ : CompactSchwartzTest := CompactSchwartzTest.coordinateDerivative j φ
  have hm : MemLp (ψ.val : Spatial.EuclideanSpace3 → ℂ) 2
      (volume : Measure Spatial.EuclideanSpace3) := ψ.val.memLp 2 volume
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => ‖ψ.val x‖ ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have he (x : Spatial.EuclideanSpace3) : ψ.val x =
      fderiv ℝ φ.val x (momentumAxis j) :=
    CompactSchwartzTest.coordinateDerivative_apply j φ x
  have hi' : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2) (volume : Measure Spatial.EuclideanSpace3) :=
    hi.congr (Filter.Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖ ^ 2) (he x)))
  exact hi'.integrableOn

/-- The actual line energy is integrable on the cube. -/
lemma integrableOn_cubeCoordinateEnergy (φ : CompactSchwartzTest)
    (a b : ℝ) (hab : a ≤ b) (j : Fin 3) :
    IntegrableOn (cubeCoordinateEnergy φ.val a b j) (coordinateCube a b) volume :=
  (coordinateCube_resampling_integrable_integral a b hab j
    (fun x => ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2)
    (integrableOn_compactTest_coordinate_energy φ a b j)).1

/-- Exactly one factor of the side length is contributed by the unused
selected base coordinate. -/
theorem integral_cubeCoordinateEnergy (φ : CompactSchwartzTest)
    (a b : ℝ) (hab : a ≤ b) (j : Fin 3) :
    (∫ x in coordinateCube a b, cubeCoordinateEnergy φ.val a b j x) =
      (b - a) * (∫ x in coordinateCube a b, ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2) :=
  (coordinateCube_resampling_integrable_integral a b hab j
    (fun x => ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2)
    (integrableOn_compactTest_coordinate_energy φ a b j)).2

end Spatial.Analysis
