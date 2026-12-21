import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddKernel
import ExcitationUpperBound.Analysis.Potential.NewtonPotentialIntegral
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationSpatial

/-! Orthogonal covariance of the literal normalized Coulomb source and real form. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma translation_coulomb_orthogonal
    (ρ : Spatial.EuclideanSpace3 → ℂ)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential (fun y => ρ (U y)) x = coulombPotential ρ (U x) := by
  unfold coulombPotential
  have he := (measurePreserving_spatialOrthogonal U).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun y : Spatial.EuclideanSpace3 => (‖U x - y‖⁻¹ : ℂ) * ρ y)
  calc
    _ = ∫ y : Spatial.EuclideanSpace3,
        (‖U x - U y‖⁻¹ : ℂ) * ρ (U y) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [← U.map_sub, U.norm_map]
    _ = _ := he

private lemma translation_unit_potential_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) :
    pekarUnitChoquardPotential (U x) = pekarUnitChoquardPotential x := by
  rw [pekarUnitChoquardPotential_radial_real,
    pekarUnitChoquardPotential_radial_real, U.norm_map]

private lemma translation_crossDensity_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) :
    sobolevCrossDensity pekarUnitChoquard (sobolevOrthogonalIsometry U g)
      =ᵐ[volume]
        (fun x => sobolevCrossDensity pekarUnitChoquard g (U x)) := by
  have hqU := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    pekarUnitChoquard_zeroth_ae
  have hg : (sobolevOrthogonalIsometry U g).val (SobolevMultiIndex.zero 1)
      =ᵐ[volume] (fun x => g.val (SobolevMultiIndex.zero 1) (U x)) := by
    rw [sobolevOrthogonalIsometry_zero]
    exact orthogonalPullback_ae U _
  filter_upwards [hg,
    pekarUnitChoquard_zeroth_ae, hqU] with x hg hq hqU
  change (sobolevOrthogonalIsometry U g).val (SobolevMultiIndex.zero 1) x =
    g.val (SobolevMultiIndex.zero 1) (U x) at hg
  change pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x =
    pekarUnitChoquardRepresentative x at hq
  change pekarUnitChoquard.val (SobolevMultiIndex.zero 1) (U x) =
    pekarUnitChoquardRepresentative (U x) at hqU
  unfold sobolevCrossDensity
  rw [hg, hq, hqU,
    pekarUnitChoquardRepresentative_radial (U x) x (U.norm_map x)]

private lemma translation_linearizedCoulomb_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb (sobolevOrthogonalIsometry U g) x =
      pekarUnitLinearizedCoulomb g (U x) := by
  let ρ : Spatial.EuclideanSpace3 → ℂ :=
    fun y => (sobolevCrossDensity pekarUnitChoquard g y : ℂ)
  let σ : Spatial.EuclideanSpace3 → ℂ :=
    fun y => (sobolevCrossDensity pekarUnitChoquard
      (sobolevOrthogonalIsometry U g) y : ℂ)
  have hd : σ =ᵐ[volume] (fun y => ρ (U y)) := by
    filter_upwards [translation_crossDensity_orthogonal U g] with y hy
    exact congrArg (fun t : ℝ => (t : ℂ)) hy
  have hpot : coulombPotential σ x =
      coulombPotential (fun y => ρ (U y)) x := by
    unfold coulombPotential
    apply integral_congr_ae
    filter_upwards [hd] with y hy
    exact congrArg (fun t : ℂ => (‖x - y‖⁻¹ : ℂ) * t) hy
  change coulombPotential σ x = coulombPotential ρ (U x)
  exact hpot.trans (translation_coulomb_orthogonal ρ U x)

private lemma translation_linearizedSource_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) :
    pekarUnitLinearizedSource (sobolevOrthogonalIsometry U g) =
      orthogonalPullback U (pekarUnitLinearizedSource g) := by
  apply Lp.ext
  have hg : (sobolevOrthogonalIsometry U g).val (SobolevMultiIndex.zero 1)
      =ᵐ[volume] (fun x => g.val (SobolevMultiIndex.zero 1) (U x)) := by
    rw [sobolevOrthogonalIsometry_zero]
    exact orthogonalPullback_ae U _
  have hsU := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (pekarUnitLinearizedSource_ae g)
  filter_upwards [pekarUnitLinearizedSource_ae (sobolevOrthogonalIsometry U g),
    orthogonalPullback_ae U (pekarUnitLinearizedSource g), hsU, hg]
      with x hs hp ht hx
  rw [hs, hp, ht, hx,
    translation_linearizedCoulomb_orthogonal U g x,
    translation_unit_potential_orthogonal U x,
    pekarUnitChoquardRepresentative_radial (U x) x (U.norm_map x)]

private lemma translation_testPairing_graph_inner
    (g k : SobolevWeakSpace 1) :
    unitLinearizedTestPairing g k =
      ⟪g, k⟫_ℂ -
        ⟪pekarUnitLinearizedSource g, k.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  have hinner : ⟪g, k⟫_ℂ =
      ⟪sobolevGradientCLM g, sobolevGradientCLM k⟫_ℂ +
        ⟪g.val (SobolevMultiIndex.zero 1),
          k.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
    change ⟪g.val, k.val⟫_ℂ = _
    rw [PiLp.inner_apply, sum_sobolevOrderOneIndex, PiLp.inner_apply]
    simp only [sobolevGradientCLM_apply]
    ring
  rw [unitLinearizedTestPairing, hinner]

theorem positiveHalfSpaceGround_testPairing_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (g k : SobolevWeakSpace 1) :
    unitLinearizedTestPairing (sobolevOrthogonalIsometry U g)
      (sobolevOrthogonalIsometry U k) = unitLinearizedTestPairing g k := by
  rw [translation_testPairing_graph_inner,
    translation_testPairing_graph_inner,
    (sobolevOrthogonalIsometry U).inner_map_map,
    translation_linearizedSource_orthogonal,
    sobolevOrthogonalIsometry_zero,
    (orthogonalPullback U).inner_map_map]

theorem positiveHalfSpaceGround_realForm_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (h k : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm (sobolevRealOrthogonalIsometry U h)
      (sobolevRealOrthogonalIsometry U k) = unitLinearizedRealForm h k := by
  change (unitLinearizedTestPairing
    (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex h))
    (sobolevOrthogonalIsometry U (SobolevRealWeakSpace.toComplex k))).re = _
  exact congrArg Complex.re (positiveHalfSpaceGround_testPairing_orthogonal U _ _)

theorem positiveHalfSpaceGround_realNull_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (h : SobolevRealWeakSpace 1)
    (hnull : ∀ k : SobolevRealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∀ k : SobolevRealWeakSpace 1,
      unitLinearizedRealForm (sobolevRealOrthogonalIsometry U h) k = 0 := by
  intro k
  have he := positiveHalfSpaceGround_realForm_orthogonal U h
    ((sobolevRealOrthogonalIsometry U).symm k)
  rw [(sobolevRealOrthogonalIsometry U).apply_symm_apply,
    hnull] at he
  exact he

end Spatial.Analysis
