import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeLinearity

/-! The exact weak L₊ equation for the positive translation mode in every
spatial direction, obtained by real linearity from the coordinate equations. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma linearizedSource_add (h k : SobolevWeakSpace 1) :
    pekarUnitLinearizedSource (h + k) =
      pekarUnitLinearizedSource h + pekarUnitLinearizedSource k := by
  apply Lp.ext
  filter_upwards [pekarUnitLinearizedSource_ae (h + k),
    pekarUnitLinearizedSource_ae h, pekarUnitLinearizedSource_ae k,
    Lp.coeFn_add (pekarUnitLinearizedSource h) (pekarUnitLinearizedSource k),
    Lp.coeFn_add (h.val (SobolevMultiIndex.zero 1))
      (k.val (SobolevMultiIndex.zero 1))] with x hsum hh hk hadd hval
  rw [hsum, hadd]
  simp only [Pi.add_apply]
  rw [hh, hk]
  change (h + k).val (SobolevMultiIndex.zero 1) x =
    h.val (SobolevMultiIndex.zero 1) x + k.val (SobolevMultiIndex.zero 1) x at hval
  rw [hval, pekarUnitLinearizedCoulomb_add]
  ring

private lemma linearizedSource_real_smul (t : ℝ) (h : SobolevWeakSpace 1) :
    pekarUnitLinearizedSource (t • h) = t • pekarUnitLinearizedSource h := by
  apply Lp.ext
  filter_upwards [pekarUnitLinearizedSource_ae (t • h),
    pekarUnitLinearizedSource_ae h,
    Lp.coeFn_smul t (pekarUnitLinearizedSource h),
    Lp.coeFn_smul t (h.val (SobolevMultiIndex.zero 1))]
      with x hsum hh hs hval
  rw [hsum, hs]
  simp only [Pi.smul_apply]
  rw [hh]
  change (t • h).val (SobolevMultiIndex.zero 1) x =
    t • h.val (SobolevMultiIndex.zero 1) x at hval
  rw [hval, pekarUnitLinearizedCoulomb_real_smul]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

private lemma linearizedSource_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (h : ι → SobolevWeakSpace 1) :
    pekarUnitLinearizedSource (∑ i ∈ s, h i) =
      ∑ i ∈ s, pekarUnitLinearizedSource (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply Lp.ext
      filter_upwards [pekarUnitLinearizedSource_ae 0] with x hx
      simpa [pekarUnitLinearizedCoulomb, coulombPotential,
        sobolevCrossDensity] using hx
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [linearizedSource_add, ih]

private lemma weakEquation_add {u v f g : Spatial.OnePhonon}
    (hu : WeakLaplacianEquation 1 u f)
    (hv : WeakLaplacianEquation 1 v g) :
    WeakLaplacianEquation 1 (u + v) (f + g) := by
  intro φ
  rw [inner_add_left, inner_add_left, hu φ, hv φ]

private lemma weakEquation_real_smul (t : ℝ) {u f : Spatial.OnePhonon}
    (hu : WeakLaplacianEquation 1 u f) :
    WeakLaplacianEquation 1 (t • u) (t • f) := by
  intro φ
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    Complex.conj_ofReal, hu φ]

private lemma weakEquation_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u f : ι → Spatial.OnePhonon)
    (hw : ∀ i ∈ s, WeakLaplacianEquation 1 (u i) (f i)) :
    WeakLaplacianEquation 1 (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeakLaplacianEquation]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact weakEquation_add (hw a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)))

theorem positiveHalfSpaceMode_normal_weak_equation (n : Spatial.EuclideanSpace3) :
    WeakLaplacianEquation 1
      ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1))
      (pekarUnitLinearizedSource (positiveHalfSpaceModeSobolev n)) := by
  rw [positiveHalfSpaceModeSobolev_eq_axis_sum]
  have hsource : pekarUnitLinearizedSource
      (∑ j : Fin 3, (n j : ℝ) • positiveHalfSpaceModeSobolev (momentumAxis j)) =
      ∑ j : Fin 3, (n j : ℝ) •
        pekarUnitLinearizedSource (positiveHalfSpaceModeSobolev (momentumAxis j)) := by
    rw [linearizedSource_sum]
    simp only [linearizedSource_real_smul]
  rw [hsource]
  have hcoord : (∑ j : Fin 3,
      (n j : ℝ) • positiveHalfSpaceModeSobolev (momentumAxis j)).val
        (SobolevMultiIndex.zero 1) =
      ∑ j : Fin 3, (n j : ℝ) •
        (positiveHalfSpaceModeSobolev (momentumAxis j)).val
          (SobolevMultiIndex.zero 1) := by
    change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
      (∑ j : Fin 3, (n j : ℝ) •
        positiveHalfSpaceModeSobolev (momentumAxis j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
      ((n j : ℝ) • positiveHalfSpaceModeSobolev (momentumAxis j)) = _
    rw [ContinuousLinearMap.map_smul_of_tower]
    rfl
  rw [hcoord]
  apply weakEquation_sum Finset.univ
  · intro j _
    exact weakEquation_real_smul (n j) (positiveHalfSpaceMode_axis_weak_equation j)

theorem positiveHalfSpaceMode_normal_domain_and_weak_equation
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n) ∈
        halfSpaceZeroBoundaryGraph n ∧
      WeakLaplacianEquation 1
        ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1))
        (pekarUnitLinearizedSource (positiveHalfSpaceModeSobolev n)) :=
  ⟨positiveHalfSpaceModeSobolev_mem_zeroBoundary n hn,
    positiveHalfSpaceMode_normal_weak_equation n⟩

end Spatial.Analysis
