import StrongCoupling.Spatial.Analysis.Fourier
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoordinateLimits
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction

/-! The existing L² dilation lifted to the original order-one weak graph.
Its convention is a^(-3/2)u(x/a); source t^(3/2)u(tx) uses a=t⁻¹. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

def CompactSchwartzTest.dilate (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) :
    CompactSchwartzTest :=
  ⟨schwartzDilation a ha φ.val, by
    change HasCompactSupport (fun x => (dilationAmplitude a : ℂ) • φ.val (a⁻¹ • x))
    exact (φ.property.comp_homeomorph
      (spatialScale a⁻¹ (inv_ne_zero ha.ne')).toHomeomorph).comp_left
        (g := fun z : ℂ => (dilationAmplitude a : ℂ) • z) (by simp)⟩

@[simp] lemma CompactSchwartzTest.dilate_apply (a : ℝ) (ha : 0 < a)
    (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (φ.dilate a ha).val x = (dilationAmplitude a : ℂ) • φ.val (a⁻¹ • x) := rfl

lemma CompactSchwartzTest.toLp_dilate (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) :
    CompactSchwartzTest.toLp 2 (φ.dilate a ha) =
      dilationUnitary a ha (CompactSchwartzTest.toLp 2 φ) := by
  exact (dilationUnitary_schwartz a ha φ.val).symm

lemma CompactSchwartzTest.coordinateDerivative_dilate_apply
    (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    (CompactSchwartzTest.coordinateDerivative j (φ.dilate a ha)).val x =
      a⁻¹ • ((dilationAmplitude a : ℂ) •
        (CompactSchwartzTest.coordinateDerivative j φ).val (a⁻¹ • x)) := by
  let L := (spatialScale a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearMap
  have hc := (φ.val.differentiableAt.hasFDerivAt.comp x L.hasFDerivAt).const_smul
    (dilationAmplitude a : ℂ)
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℂ => T (momentumAxis j)) hc.fderiv
  change fderiv ℝ (fun y => (dilationAmplitude a : ℂ) • φ.val (a⁻¹ • y)) x (momentumAxis j) =
    (dilationAmplitude a : ℂ) •
      (fderiv ℝ φ.val (a⁻¹ • x)) (a⁻¹ • momentumAxis j) at he
  change fderiv ℝ (fun y => (dilationAmplitude a : ℂ) • φ.val (a⁻¹ • y)) x (momentumAxis j) = _
  rw [he]
  rw [map_smul, smul_comm]
  rfl

lemma CompactSchwartzTest.toLp_coordinateDerivative_dilate
    (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) (j : Fin 3) :
    CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j (φ.dilate a ha)) =
      a⁻¹ • dilationUnitary a ha
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) := by
  apply Lp.ext
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure Spatial.EuclideanSpace3)
    (inv_ne_zero ha.ne')).ae
      (CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ))
  filter_upwards [CompactSchwartzTest.toLp_ae 2
      (CompactSchwartzTest.coordinateDerivative j (φ.dilate a ha)), hp,
    dilationClass_ae a ha (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
    Lp.coeFn_smul a⁻¹ (dilationUnitary a ha
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)))]
      with x hd hp hs hm
  rw [hd, hm]
  change (CompactSchwartzTest.coordinateDerivative j (φ.dilate a ha)).val x =
    a⁻¹ • dilationClass a ha (CompactSchwartzTest.toLp 2
      (CompactSchwartzTest.coordinateDerivative j φ)) x
  rw [hs]
  change (CompactSchwartzTest.coordinateDerivative j (φ.dilate a ha)).val x =
    a⁻¹ • ((dilationAmplitude a : ℂ) •
      CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ) (a⁻¹ • x))
  rw [hp]
  exact CompactSchwartzTest.coordinateDerivative_dilate_apply a ha φ j x

private def dilationCoordinates (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    SobolevAmbient 1 :=
  sobolevOrderOneCoordinates (dilationUnitary a ha (g.val (SobolevMultiIndex.zero 1)))
    (fun j => a⁻¹ • dilationUnitary a ha (g.val (sobolevFirstIndex j)))

private lemma dilationCoordinates_mem (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    dilationCoordinates a ha g ∈ sobolevWeakGraph 1 := by
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 g
  have hv (β : SobolevMultiIndex 1) :
      Tendsto (fun k => (compactTestToSobolev 1 ((φ k).dilate a ha)).val β) atTop
        (𝓝 (dilationCoordinates a ha g β)) := by
    obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
    cases o with
    | none =>
      change Tendsto (fun k => (compactTestToSobolev 1 ((φ k).dilate a ha)).val
        (SobolevMultiIndex.zero 1)) atTop (𝓝 (dilationCoordinates a ha g (SobolevMultiIndex.zero 1)))
      have hc := ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous.tendsto g).comp ht
      have hd := ((dilationUnitary a ha (H := ℂ)).continuous.tendsto _).comp hc
      change Tendsto (fun k => dilationUnitary a ha
        ((compactTestToSobolev 1 (φ k)).val (SobolevMultiIndex.zero 1))) atTop
          (𝓝 (dilationUnitary a ha (g.val (SobolevMultiIndex.zero 1)))) at hd
      simpa only [Function.comp_def, compactTestToSobolev_zeroth, CompactSchwartzTest.toLp_dilate,
        dilationCoordinates, sobolevOrderOneCoordinates_zero] using hd
    | some j =>
      change Tendsto (fun k => (compactTestToSobolev 1 ((φ k).dilate a ha)).val
        (sobolevFirstIndex j)) atTop (𝓝 (dilationCoordinates a ha g (sobolevFirstIndex j)))
      have hc := ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).continuous.tendsto g).comp ht
      have hd := (((dilationUnitary a ha (H := ℂ)).continuous.tendsto _).comp hc).const_smul a⁻¹
      change Tendsto (fun k => a⁻¹ • dilationUnitary a ha
        ((compactTestToSobolev 1 (φ k)).val (sobolevFirstIndex j))) atTop
          (𝓝 (a⁻¹ • dilationUnitary a ha (g.val (sobolevFirstIndex j)))) at hd
      simpa only [Function.comp_def, compactTestToSobolev_first_coordinate,
        CompactSchwartzTest.toLp_coordinateDerivative_dilate, dilationCoordinates,
        sobolevOrderOneCoordinates_first] using hd
  obtain ⟨f, hf, _⟩ := exists_sobolevWeakSpace_coordinate_limit
    (fun k => compactTestToSobolev 1 ((φ k).dilate a ha))
    (fun β => dilationCoordinates a ha g β) hv
  have he : f.val = dilationCoordinates a ha g := by
    apply WithLp.ofLp_injective 2
    funext β
    exact hf β
  rw [← he]
  exact f.property

def sobolevDilation (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) : SobolevWeakSpace 1 :=
  ⟨dilationCoordinates a ha g, dilationCoordinates_mem a ha g⟩

@[simp] lemma sobolevDilation_zeroth (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    (sobolevDilation a ha g).val (SobolevMultiIndex.zero 1) =
      dilationUnitary a ha (g.val (SobolevMultiIndex.zero 1)) :=
  sobolevOrderOneCoordinates_zero _ _

@[simp] lemma sobolevDilation_first (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) (j : Fin 3) :
    (sobolevDilation a ha g).val (sobolevFirstIndex j) =
      a⁻¹ • dilationUnitary a ha (g.val (sobolevFirstIndex j)) :=
  sobolevOrderOneCoordinates_first _ _ j

lemma sobolevDilation_mass (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    ‖(sobolevDilation a ha g).val (SobolevMultiIndex.zero 1)‖ =
      ‖g.val (SobolevMultiIndex.zero 1)‖ := by
  rw [sobolevDilation_zeroth, (dilationUnitary a ha).norm_map]

lemma sobolevDilation_compactTest (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) :
    sobolevDilation a ha (compactTestToSobolev 1 φ) =
      compactTestToSobolev 1 (φ.dilate a ha) := by
  apply sobolevWeakSpace_zeroth_injective 1
  change (sobolevDilation a ha (compactTestToSobolev 1 φ)).val (SobolevMultiIndex.zero 1) =
    (compactTestToSobolev 1 (φ.dilate a ha)).val (SobolevMultiIndex.zero 1)
  rw [sobolevDilation_zeroth, compactTestToSobolev_zeroth, compactTestToSobolev_zeroth]
  exact (CompactSchwartzTest.toLp_dilate a ha φ).symm

lemma CompactSchwartzTest.norm_toLp_dilate (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) :
    ‖CompactSchwartzTest.toLp 2 (φ.dilate a ha)‖ = ‖CompactSchwartzTest.toLp 2 φ‖ := by
  rw [toLp_dilate, (dilationUnitary a ha).norm_map]

lemma CompactSchwartzTest.dilate_gradient_energy (a : ℝ) (ha : 0 < a) (φ : CompactSchwartzTest) :
    (∑ j : Fin 3, ‖CompactSchwartzTest.toLp 2
      (CompactSchwartzTest.coordinateDerivative j (φ.dilate a ha))‖ ^ 2) =
      (a⁻¹) ^ 2 * ∑ j : Fin 3, ‖CompactSchwartzTest.toLp 2
        (CompactSchwartzTest.coordinateDerivative j φ)‖ ^ 2 := by
  simp only [toLp_coordinateDerivative_dilate, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le), LinearIsometryEquiv.norm_map, mul_pow, Finset.mul_sum]

theorem sobolevDilation_gradient_energy (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    (∑ j : Fin 3, ‖(sobolevDilation a ha g).val (sobolevFirstIndex j)‖ ^ 2) =
      (a⁻¹) ^ 2 * ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2 := by
  simp only [sobolevDilation_first, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    LinearIsometryEquiv.norm_map, mul_pow, Finset.mul_sum]

theorem sobolevDilation_inverse (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    sobolevDilation a ha (sobolevDilation a⁻¹ (inv_pos.mpr ha) g) = g := by
  apply sobolevWeakSpace_zeroth_injective 1
  simp only [sobolevDilation_zeroth]
  exact dilationClass_inverse a ha _

theorem sobolevDilation_inverse_right (a : ℝ) (ha : 0 < a) (g : SobolevWeakSpace 1) :
    sobolevDilation a⁻¹ (inv_pos.mpr ha) (sobolevDilation a ha g) = g := by
  simpa only [inv_inv] using sobolevDilation_inverse a⁻¹ (inv_pos.mpr ha) g

end Spatial.Analysis
