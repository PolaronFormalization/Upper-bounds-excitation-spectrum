import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfEquation

/-! Genuine compact-test weak formulation of the reflected-kernel equation on
the open half-space, using the original H¹ mode and its L² source. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma positiveHalfSpaceMode_half_source_eq
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
        (2 : ℂ) * (pekarUnitLinearizedCoulomb (positiveHalfSpaceModeSobolev n) x *
          pekarUnitChoquardRepresentative x) =
      pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
        ((∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n y).re : ℝ) : ℂ) := by
  have hc := positiveHalfSpaceMode_classical_equation n x
  have hh := positiveHalfSpaceMode_halfSpace_equation n hn x hx
  linear_combination hh - hc

/-- The distributional L₊ equation on H, tested against actual compact
smooth tests supported strictly inside H. The kernel integral is literal. -/
theorem positiveHalfSpaceMode_halfSpace_weak_equation
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    ⟪sobolevEllipticTestOperator 1 (compactTestToSobolev 2 φ.val),
      (positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ∫ x in positiveNormalHalfSpace n, star (φ.val.val x) *
        (pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
          ((∫ y in positiveNormalHalfSpace n,
            positiveHalfSpaceModeKernel n x y *
              (positiveHalfSpaceModeRepresentative n y).re : ℝ) : ℂ)) := by
  let h := positiveHalfSpaceModeSobolev n
  let F : Spatial.EuclideanSpace3 → ℂ := fun x =>
    pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
      ((∫ y in positiveNormalHalfSpace n,
        positiveHalfSpaceModeKernel n x y *
          (positiveHalfSpaceModeRepresentative n y).re : ℝ) : ℂ)
  have hw := positiveHalfSpaceMode_normal_weak_equation n φ.val
  have hrev : ⟪sobolevEllipticTestOperator 1 (compactTestToSobolev 2 φ.val),
      h.val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ⟪CompactSchwartzTest.toLp 2 φ.val, pekarUnitLinearizedSource h⟫_ℂ := by
    calc
      _ = star ⟪h.val (SobolevMultiIndex.zero 1),
          sobolevEllipticTestOperator 1 (compactTestToSobolev 2 φ.val)⟫_ℂ :=
        (inner_conj_symm _ _).symm
      _ = star ⟪pekarUnitLinearizedSource h,
          CompactSchwartzTest.toLp 2 φ.val⟫_ℂ := congrArg star hw
      _ = _ := inner_conj_symm _ _
  rw [hrev, L2.inner_def]
  simp only [RCLike.inner_apply']
  rw [← integral_indicator (isOpen_affinePositiveHalfSpace n 0).measurableSet]
  apply integral_congr_ae
  filter_upwards [CompactSchwartzTest.toLp_ae 2 φ.val,
    pekarUnitLinearizedSource_ae h,
    positiveHalfSpaceModeSobolev_zeroth_ae n] with x hφ hs hp
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · rw [Set.indicator_of_mem hx, hφ, hs, hp]
    change star (φ.val.val x) *
      (pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
        (2 : ℂ) * (pekarUnitLinearizedCoulomb h x *
          pekarUnitChoquardRepresentative x)) = star (φ.val.val x) * F x
    rw [positiveHalfSpaceMode_half_source_eq n hn x hx]
  · have hz : φ.val.val x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hsup
      exact hx (φ.property hsup)
    rw [Set.indicator_of_notMem hx, hφ, hz]
    simp

end Spatial.Analysis
