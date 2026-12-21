import ExcitationUpperBound.Analysis.Sobolev.SobolevLocalSubsequence
import ExcitationUpperBound.Pekar.VanishingCubes
import ExcitationUpperBound.Pekar.EnergySplitting
import ExcitationUpperBound.Pekar.Functional.MassLoss
import ExcitationUpperBound.Pekar.StrongRemainder

/-! The centered step of Pekar compactness: a fixed positive unit-cube mass
prevents a zero weak limit, strict binding recovers all mass, and coercivity
turns the actual remainder into strong H¹ convergence. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma bounded_pekarClosedUnitCube : Bornology.IsBounded (pekarClosedLatticeCube 0) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have he : pekarClosedLatticeCube 0 =
      e ⁻¹' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
    ext x
    change (∀ j, ((0 : Fin 3 → ℤ) j : ℝ) ≤ x j ∧ x j ≤ ((0 : Fin 3 → ℤ) j : ℝ) + 1) ↔
      ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Icc (0 : ℝ) 1
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_univ, true_implies, mem_Icc]
  rw [he]
  exact (e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)).isBounded

private lemma bounded_pekarUnitCube : Bornology.IsBounded (pekarLatticeCube 0) :=
  bounded_pekarClosedUnitCube.subset (pekarLatticeCube_subset_closed 0)

private def unitCubeRestriction : Spatial.OnePhonon →L[ℂ]
    Lp ℂ 2 (volume.restrict (pekarLatticeCube 0)) :=
  LpToLpRestrictCLM E ℂ ℂ volume 2 (pekarLatticeCube 0)

/-- A normalized minimizing sequence carrying fixed positive mass in the
actual half-open unit cube has a strongly convergent H¹ subsequence. -/
theorem pekar_centered_compactness (v : ℕ → SobolevWeakSpace 1) {B η : ℝ}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hmass : ∀ n, ‖(v n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => pekarElectronEnergy (v n)) atTop (𝓝 (pekarMassEnergy 1)))
    (hη : 0 < η)
    (hconcentration : ∀ n, η ≤
      ‖LpToLpRestrictCLM E ℂ ℂ volume 2 (pekarLatticeCube 0)
        ((v n).val (SobolevMultiIndex.zero 1))‖ ^ 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : SobolevWeakSpace 1,
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy u = pekarMassEnergy 1 ∧
      Tendsto (fun n => v (σ n)) atTop (𝓝 u) := by
  obtain ⟨σ, hσ, u, huB, hw, hliminf, hcoord, hlocal⟩ :=
    SobolevWeakSpace.exists_weak_boundedSetSubsequence v hB
  let w := fun n => v (σ n)
  let r := fun n => w n - u
  have hmassw (n : ℕ) : ‖(w n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := hmass (σ n)
  have hloc := hlocal (pekarLatticeCube 0) bounded_pekarUnitCube
  have hconclimit : η ≤ ‖unitCubeRestriction (u.val (SobolevMultiIndex.zero 1))‖ ^ 2 := by
    apply ge_of_tendsto (hloc.norm.pow 2)
    exact Eventually.of_forall fun n => hconcentration (σ n)
  have humass : 0 < ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
    by_contra hn
    have hz : u.val (SobolevMultiIndex.zero 1) = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
    rw [hz, map_zero, norm_zero] at hconclimit
    norm_num at hconclimit
    linarith
  have hmdef := pekar_weak_mass_splitting w u hw
  have hmrem : Tendsto (fun n => ‖(r n).val (SobolevMultiIndex.zero 1)‖ ^ 2) atTop
      (𝓝 (1 - ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2)) := by
    have ht := (tendsto_const_nhds (x := 1 - ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2)).sub hmdef
    convert ht using 1
    · funext n
      rw [hmassw]
      dsimp [r]
      ring
    · simp
  have humass1 : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≤ 1 := by
    have hh := ge_of_tendsto hmrem (Eventually.of_forall fun n => sq_nonneg
      ‖(r n).val (SobolevMultiIndex.zero 1)‖)
    linarith
  have hew : Tendsto (fun n => pekarElectronEnergy (w n)) atTop (𝓝 (pekarMassEnergy 1)) :=
    henergy.comp hσ.tendsto_atTop
  have hedef := pekar_energy_splitting w u hw (fun R hR =>
    hlocal (Metric.closedBall 0 R) Metric.isBounded_closedBall)
  have herem : Tendsto (fun n => pekarElectronEnergy (r n)) atTop
      (𝓝 (pekarMassEnergy 1 - pekarElectronEnergy u)) := by
    have ht := (hew.sub_const (pekarElectronEnergy u)).sub hedef
    convert ht using 1
    · funext n
      dsimp [r]
      ring
    · simp
  obtain ⟨hunorm, huenergy⟩ := pekar_no_partial_mass u r humass humass1 hmrem herem
  have hm0 : Tendsto (fun n => ‖(r n).val (SobolevMultiIndex.zero 1)‖) atTop (𝓝 0) := by
    rw [hunorm] at hmrem
    have ht := (Real.continuous_sqrt.tendsto 0).comp (by simpa using hmrem)
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using ht
  have he0 : Tendsto (fun n => pekarElectronEnergy (r n)) atTop (𝓝 0) := by
    simpa only [huenergy, sub_self] using herem
  have hr0 := pekar_strong_zero_of_mass_energy_zero r hm0 he0
  refine ⟨σ, hσ, u, hunorm, huenergy, ?_⟩
  have ht := hr0.add_const u
  simpa only [r, w, sub_add_cancel, zero_add] using ht

/-- The concentration premise can be supplied as the literal cube integral. -/
theorem pekar_centered_compactness_of_integral (v : ℕ → SobolevWeakSpace 1) {B η : ℝ}
    (hB : ∀ n, ‖v n‖ ≤ B)
    (hmass : ∀ n, ‖(v n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => pekarElectronEnergy (v n)) atTop (𝓝 (pekarMassEnergy 1)))
    (hη : 0 < η)
    (hconcentration : ∀ n, η ≤ ∫ x in pekarLatticeCube 0,
      ‖(v n).val (SobolevMultiIndex.zero 1) x‖ ^ 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : SobolevWeakSpace 1,
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy u = pekarMassEnergy 1 ∧
      Tendsto (fun n => v (σ n)) atTop (𝓝 u) := by
  apply pekar_centered_compactness v hB hmass henergy hη
  intro n
  have he : ‖LpToLpRestrictCLM E ℂ ℂ volume 2 (pekarLatticeCube 0)
      ((v n).val (SobolevMultiIndex.zero 1))‖ ^ 2 =
      ∫ x in pekarLatticeCube 0, ‖(v n).val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ (pekarLatticeCube 0)
      ((v n).val (SobolevMultiIndex.zero 1))] with x hx
    rw [hx]
  rw [he]
  exact hconcentration n

end Spatial.Analysis
