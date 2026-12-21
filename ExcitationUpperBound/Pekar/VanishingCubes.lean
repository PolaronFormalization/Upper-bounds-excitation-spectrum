import ExcitationUpperBound.Analysis.Oscillator.RealLineCompactTests
import ExcitationUpperBound.Analysis.CompactTestProfiles
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! The fixed translated cutoff and the literal lattice covering used in the
Pekar nonvanishing argument. The global integral estimate and its sequential
consequences are subsequent steps; this module does not assume them. -/
noncomputable section
open Set
open Classical
open scoped ContDiff
namespace Spatial.Analysis

local notation "E" => Spatial.EuclideanSpace3

def pekarLatticeCorner (a : Fin 3 → ℤ) : E := WithLp.toLp 2 (fun j => (a j : ℝ))

@[simp] lemma pekarLatticeCorner_apply (a : Fin 3 → ℤ) (j : Fin 3) :
    pekarLatticeCorner a j = (a j : ℝ) := rfl

def pekarLatticeCube (a : Fin 3 → ℤ) : Set E :=
  {x | ∀ j, (a j : ℝ) ≤ x j ∧ x j < (a j : ℝ) + 1}

def pekarClosedLatticeCube (a : Fin 3 → ℤ) : Set E :=
  {x | ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (a j : ℝ) + 1}

def pekarEnlargedLatticeCube (a : Fin 3 → ℤ) : Set E :=
  {x | ∀ j, (a j : ℝ) - 1 ≤ x j ∧ x j < (a j : ℝ) + 2}

lemma pekarLatticeCube_subset_closed (a : Fin 3 → ℤ) :
    pekarLatticeCube a ⊆ pekarClosedLatticeCube a := by
  intro x hx j
  exact ⟨(hx j).1, (hx j).2.le⟩

lemma measurableSet_pekarLatticeCube (a : Fin 3 → ℤ) :
    MeasurableSet (pekarLatticeCube a) := by
  have he : pekarLatticeCube a = ⋂ j : Fin 3,
      (fun x : E => x j) ⁻¹' Ico (a j : ℝ) ((a j : ℝ) + 1) := by
    ext x
    simp [pekarLatticeCube]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.measurable

lemma pekarLatticeCube_floor (x : E) :
    x ∈ pekarLatticeCube (fun j => ⌊x j⌋) := by
  intro j
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma iUnion_pekarLatticeCube : (⋃ a : Fin 3 → ℤ, pekarLatticeCube a) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨fun j => ⌊x j⌋, pekarLatticeCube_floor x⟩

lemma pairwiseDisjoint_pekarLatticeCube :
    Pairwise (fun a b => Disjoint (pekarLatticeCube a) (pekarLatticeCube b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro x ha hb
  apply hab
  funext j
  have hfa := Int.floor_eq_on_Ico (a j) (x j) (ha j)
  have hfb := Int.floor_eq_on_Ico (b j) (x j) (hb j)
  exact hfa.symm.trans hfb

/-- One translate of the already fixed real-line χ; no new bump is chosen. -/
def pekarUnitCubeCutoff (x : E) : ℝ :=
  ∏ j : Fin 3, RealLineTestFunctions.cutoff (2 * (x j - 1 / 2))

lemma pekarUnitCubeCutoff_contDiff : ContDiff ℝ ∞ pekarUnitCubeCutoff := by
  apply contDiff_prod
  intro j hj
  apply RealLineTestFunctions.cutoff_contDiff.comp
  exact contDiff_const.mul ((EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.sub contDiff_const)

lemma pekarUnitCubeCutoff_nonneg (x : E) : 0 ≤ pekarUnitCubeCutoff x :=
  Finset.prod_nonneg fun j _ => RealLineTestFunctions.cutoff_nonneg _

lemma pekarUnitCubeCutoff_le_one (x : E) : pekarUnitCubeCutoff x ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => RealLineTestFunctions.cutoff_nonneg _)
    (fun j _ => RealLineTestFunctions.cutoff_le_one _)

lemma pekarUnitCubeCutoff_eq_one {x : E} (hx : x ∈ pekarClosedLatticeCube 0) :
    pekarUnitCubeCutoff x = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  apply RealLineTestFunctions.cutoff_eq_one
  have hxj := hx j
  simp only [Pi.zero_apply, Int.cast_zero] at hxj
  rw [abs_le]
  constructor <;> linarith [hxj.1, hxj.2]

lemma pekarUnitCubeCutoff_support : Function.support pekarUnitCubeCutoff ⊆
    {x : E | ∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)} := by
  intro x hx j
  have hne : RealLineTestFunctions.cutoff (2 * (x j - 1 / 2)) ≠ 0 := by
    intro hz
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) hz
  have ht : |2 * (x j - 1 / 2)| < 2 := by
    by_contra hn
    exact hne (RealLineTestFunctions.cutoff_eq_zero (le_of_not_gt hn))
  rw [abs_lt] at ht
  constructor <;> linarith [ht.1, ht.2]

lemma pekarUnitCubeCutoff_hasCompactSupport : HasCompactSupport pekarUnitCubeCutoff := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have hk : IsCompact {x : E | ∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)} := by
    have he : {x : E | ∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)} =
        e ⁻¹' Set.pi univ (fun _ : Fin 3 => Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      ext x
      change (∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)) ↔
        ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)
      simp only [mem_univ, true_implies]
    rw [he]
    exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  exact HasCompactSupport.of_support_subset_isCompact hk pekarUnitCubeCutoff_support

def pekarCubeCutoff (a : Fin 3 → ℤ) (x : E) : ℝ :=
  pekarUnitCubeCutoff (x - pekarLatticeCorner a)

lemma pekarCubeCutoff_contDiff (a : Fin 3 → ℤ) : ContDiff ℝ ∞ (pekarCubeCutoff a) :=
  pekarUnitCubeCutoff_contDiff.comp (contDiff_id.sub contDiff_const)

lemma pekarCubeCutoff_hasCompactSupport (a : Fin 3 → ℤ) :
    HasCompactSupport (pekarCubeCutoff a) := by
  change HasCompactSupport (fun x : E => pekarUnitCubeCutoff (x - pekarLatticeCorner a))
  simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
    pekarUnitCubeCutoff_hasCompactSupport.comp_homeomorph
      (Homeomorph.addRight (-pekarLatticeCorner a))

def pekarCubeCutoffTest (a : Fin 3 → ℤ) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (pekarCubeCutoff a)
    (pekarCubeCutoff_contDiff a) (pekarCubeCutoff_hasCompactSupport a)

lemma pekarCubeCutoff_nonneg (a : Fin 3 → ℤ) (x : E) : 0 ≤ pekarCubeCutoff a x :=
  pekarUnitCubeCutoff_nonneg _

lemma pekarCubeCutoff_le_one (a : Fin 3 → ℤ) (x : E) : pekarCubeCutoff a x ≤ 1 :=
  pekarUnitCubeCutoff_le_one _

lemma pekarCubeCutoff_eq_one (a : Fin 3 → ℤ) {x : E}
    (hx : x ∈ pekarClosedLatticeCube a) : pekarCubeCutoff a x = 1 := by
  apply pekarUnitCubeCutoff_eq_one
  intro j
  simp only [PiLp.sub_apply, pekarLatticeCorner_apply, Pi.zero_apply, Int.cast_zero, zero_add]
  change (0 : ℝ) ≤ x j - (a j : ℝ) ∧ x j - (a j : ℝ) ≤ 1
  constructor <;> linarith [(hx j).1, (hx j).2]

lemma pekarCubeCutoff_support (a : Fin 3 → ℤ) :
    Function.support (pekarCubeCutoff a) ⊆ pekarEnlargedLatticeCube a := by
  intro x hx j
  have ht := pekarUnitCubeCutoff_support hx j
  simp only [mem_Icc, PiLp.sub_apply, pekarLatticeCorner_apply] at ht
  change (-1 / 2 : ℝ) ≤ x j - (a j : ℝ) ∧ x j - (a j : ℝ) ≤ 3 / 2 at ht
  constructor <;> linarith [ht.1, ht.2]

/-- The same global differential bound works for every integer translate. -/
lemma pekarCubeCutoff_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a : Fin 3 → ℤ, ∀ x : E, ‖fderiv ℝ (pekarCubeCutoff a) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (pekarUnitCubeCutoff_hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (pekarUnitCubeCutoff_contDiff.continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg (fderiv ℝ pekarUnitCubeCutoff 0)).trans (hC 0), ?_⟩
  intro a x
  change ‖fderiv ℝ (fun y => pekarUnitCubeCutoff (y - pekarLatticeCorner a)) x‖ ≤ C
  rw [fderiv_comp_sub]
  exact hC _

/-- The only possible lower corners of an enlarged cube containing x. -/
def pekarCubeNeighbors (x : E) : Finset (Fin 3 → ℤ) :=
  Finset.univ.image (fun d : Fin 3 → Fin 3 => fun j => ⌊x j⌋ + (d j : ℕ) - 1)

lemma card_pekarCubeNeighbors_le (x : E) : (pekarCubeNeighbors x).card ≤ 27 := by
  calc
    _ ≤ (Finset.univ : Finset (Fin 3 → Fin 3)).card := Finset.card_image_le
    _ = 27 := by norm_num

lemma mem_pekarCubeNeighbors_of_mem_enlarged (a : Fin 3 → ℤ) {x : E}
    (hx : x ∈ pekarEnlargedLatticeCube a) : a ∈ pekarCubeNeighbors x := by
  have hb (j : Fin 3) : ⌊x j⌋ - 1 ≤ a j ∧ a j ≤ ⌊x j⌋ + 1 := by
    have hfloor := Int.floor_le (x j)
    have hceil := Int.lt_floor_add_one (x j)
    have hleft : (⌊x j⌋ : ℝ) < ((a j + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [(hx j).2]
    have hright : (a j : ℝ) < ((⌊x j⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [(hx j).1]
    have hleft' : ⌊x j⌋ < a j + 2 := by exact_mod_cast hleft
    have hright' : a j < ⌊x j⌋ + 2 := by exact_mod_cast hright
    omega
  let d : Fin 3 → Fin 3 := fun j =>
    ⟨(a j - ⌊x j⌋ + 1).toNat, by have := hb j; omega⟩
  apply Finset.mem_image.mpr
  refine ⟨d, Finset.mem_univ _, ?_⟩
  funext j
  change ⌊x j⌋ + ((a j - ⌊x j⌋ + 1).toNat : ℤ) - 1 = a j
  have := hb j
  omega

/-- Uniform overlap is proved for every finite collection, with the literal
27 possible integer shifts; it is ready for finite-sum integral estimates. -/
theorem pekarEnlargedLatticeCube_overlap (s : Finset (Fin 3 → ℤ)) (x : E) :
    ∑ a ∈ s, (if x ∈ pekarEnlargedLatticeCube a then (1 : ℝ) else 0) ≤ 27 := by
  have hsub : s.filter (fun a => x ∈ pekarEnlargedLatticeCube a) ⊆ pekarCubeNeighbors x := by
    intro a ha
    exact mem_pekarCubeNeighbors_of_mem_enlarged a (Finset.mem_filter.mp ha).2
  have hc := (Finset.card_le_card hsub).trans (card_pekarCubeNeighbors_le x)
  simpa only [Finset.sum_boole] using (show
    ((s.filter (fun a => x ∈ pekarEnlargedLatticeCube a)).card : ℝ) ≤ 27 by exact_mod_cast hc)

end Spatial.Analysis
