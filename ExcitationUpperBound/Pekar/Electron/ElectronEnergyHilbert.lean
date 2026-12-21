import ExcitationUpperBound.Pekar.Electron.ElectronEnergyCore
import Mathlib.Analysis.LocallyConvex.Bounded

/-! The genuine electron energy Hilbert structure on the original orthogonal
subtype, supplied explicitly rather than replacing its global H¹ instances. -/
noncomputable section
open MeasureTheory Set Bornology
open scoped ContDiff Topology InnerProductSpace
namespace Spatial.Analysis

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

private lemma energy_diagonal_continuous :
    ContinuousAt (fun x : pekarElectronOrthogonal u =>
      pekarElectronSesq u hmass henergy x.val x.val) 0 :=
  ((continuous_pekarElectronSesq_diagonal u hmass henergy).comp continuous_subtype_val).continuousAt

include r hr hpos hu in
private lemma energy_unitBall_bounded :
    IsVonNBounded ℂ {x : pekarElectronOrthogonal u |
      (pekarElectronSesq u hmass henergy x.val x.val).re < 1} := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  letI : NormedSpace ℂ (pekarElectronOrthogonal u) :=
    Submodule.normedSpace (𝕜 := ℂ) (R := ℂ) (pekarElectronOrthogonal u)
  apply NormedSpace.isVonNBounded_of_isBounded (E := pekarElectronOrthogonal u) ℂ
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.sqrt (1 / c), ?_⟩
  intro x hx
  change (pekarElectronSesq u hmass henergy x.val x.val).re < 1 at hx
  rw [pekarElectronSesq_re_self] at hx
  have hl := (hb x.val ((mem_pekarElectronOrthogonal u x.val).mp x.property)).1
  have hs : ‖x.val‖ ^ 2 ≤ 1 / c := (le_div_iff₀ hc).mpr (by nlinarith)
  exact Real.le_sqrt_of_sq_le hs

/-- The actual energy norm, supplied explicitly with the original topology. -/
@[instance_reducible]
def pekarElectronEnergyNormedGroup : NormedAddCommGroup (pekarElectronOrthogonal u) :=
  (pekarElectronEnergyCore u hmass henergy r hr hpos hu).toNormedAddCommGroupOfTopology
    (energy_diagonal_continuous u hmass henergy)
    (energy_unitBall_bounded u hmass henergy r hr hpos hu)

/-- The inner product is indexed by the explicit energy norm structure. -/
@[instance_reducible]
def pekarElectronEnergyInner :
    @InnerProductSpace ℂ (pekarElectronOrthogonal u) _
      (pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCoreOfTopology (pekarElectronEnergyCore u hmass henergy r hr hpos hu)
    (energy_diagonal_continuous u hmass henergy)
    (energy_unitBall_bounded u hmass henergy r hr hpos hu)

lemma pekarElectronEnergy_inner (x y : pekarElectronOrthogonal u) :
    @inner ℂ (pekarElectronOrthogonal u)
      (pekarElectronEnergyInner u hmass henergy r hr hpos hu).toInner x y =
        pekarElectronSesq u hmass henergy x.val y.val := rfl

lemma pekarElectronEnergy_norm_sq (x : pekarElectronOrthogonal u) :
    @norm (pekarElectronOrthogonal u)
      (pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu).toNorm x ^ 2 =
        pekarElectronForm u x.val := by
  exact ((pekarElectronEnergyInner u hmass henergy r hr hpos hu).norm_sq_eq_re_inner x).trans
    (pekarElectronSesq_re_self u hmass henergy x.val)

/-- Completeness follows from the original closed H¹ subspace and equality
of additive-group uniformities, with every structure pinned explicitly. -/
theorem pekarElectronEnergy_complete :
    @CompleteSpace (pekarElectronOrthogonal u)
      (pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu).toMetricSpace.toUniformSpace := by
  let oldU : UniformSpace (pekarElectronOrthogonal u) := inferInstance
  have hold : @CompleteSpace (pekarElectronOrthogonal u) oldU :=
    (isClosed_pekarElectronOrthogonal u).completeSpace_coe
  let oldI : @IsUniformAddGroup (pekarElectronOrthogonal u) oldU inferInstance := inferInstance
  let N := pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu
  have hnewI : @IsUniformAddGroup (pekarElectronOrthogonal u) N.toMetricSpace.toUniformSpace inferInstance :=
    @SeminormedAddCommGroup.to_isUniformAddGroup (pekarElectronOrthogonal u) N.toSeminormedAddCommGroup
  have heq : oldU = N.toMetricSpace.toUniformSpace :=
    IsUniformAddGroup.ext oldI hnewI rfl
  exact (congrArg (fun U : UniformSpace (pekarElectronOrthogonal u) =>
    @CompleteSpace (pekarElectronOrthogonal u) U) heq).mp hold

end Spatial.Analysis
