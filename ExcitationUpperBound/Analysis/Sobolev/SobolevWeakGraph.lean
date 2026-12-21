module
public import ExcitationUpperBound.Analysis.CompactTestDerivatives
public import ExcitationUpperBound.Analysis.LpTranslations
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open MeasureTheory Finset Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- The exact finite multiindex set of the weak Sobolev graph. -/
def SobolevMultiIndex (m : ℕ) := {β : Fin 3 → ℕ // ∑ j, β j ≤ m}

lemma SobolevMultiIndex.coordinate_le {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3) :
    β.val j ≤ m :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (β.val i)) (Finset.mem_univ j)).trans
    β.property

instance (m : ℕ) : Finite (SobolevMultiIndex m) := by
  apply Finite.of_injective
    (fun β : SobolevMultiIndex m => fun j : Fin 3 =>
      (⟨β.val j, Nat.lt_succ_of_le (β.coordinate_le j)⟩ : Fin (m + 1)))
  intro β γ h
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun h j)

instance (m : ℕ) : Fintype (SobolevMultiIndex m) := Fintype.ofFinite _

def SobolevMultiIndex.zero (m : ℕ) : SobolevMultiIndex m := ⟨fun _ => 0, by simp⟩

def SobolevMultiIndex.degree {m : ℕ} (β : SobolevMultiIndex m) : ℕ := ∑ j, β.val j

/-- A fixed representative word; no permutation or cast of derivative directions is implicit. -/
def SobolevMultiIndex.word {m : ℕ} (β : SobolevMultiIndex m) : List (Fin 3) :=
  List.replicate (β.val 0) 0 ++ List.replicate (β.val 1) 1 ++ List.replicate (β.val 2) 2

lemma SobolevMultiIndex.word_length {m : ℕ} (β : SobolevMultiIndex m) :
    β.word.length = β.degree := by
  simp [SobolevMultiIndex.word, SobolevMultiIndex.degree, Fin.sum_univ_three, add_assoc]

/-- The compact test derivative associated with the canonical coordinate word. -/
def sobolevTestDerivative {m : ℕ} (β : SobolevMultiIndex m) (φ : CompactSchwartzTest) :
    CompactSchwartzTest :=
  CompactSchwartzTest.iteratedCoordinateDerivative β.word.get φ

/-- The Hilbert product, carrying the sum of squared coordinate norms. -/
abbrev SobolevAmbient (m : ℕ) := PiLp 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)

/-- The weak derivative equation is a continuous complex linear functional. -/
def sobolevWeakFunctional {m : ℕ} (β : SobolevMultiIndex m) (φ : CompactSchwartzTest) :
    SobolevAmbient m →L[ℂ] ℂ :=
  (innerSL ℂ (CompactSchwartzTest.toLp 2 φ)).comp
      (PiLp.proj 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon) β) -
    ((-1 : ℂ) ^ β.degree) •
      (innerSL ℂ (CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ))).comp
        (PiLp.proj 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)
          (SobolevMultiIndex.zero m))

lemma sobolevWeakFunctional_apply {m : ℕ} (β : SobolevMultiIndex m)
    (φ : CompactSchwartzTest) (g : SobolevAmbient m) :
    sobolevWeakFunctional β φ g =
      ⟪CompactSchwartzTest.toLp 2 φ, g β⟫_ℂ - (-1 : ℂ) ^ β.degree *
        ⟪CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ),
          g (SobolevMultiIndex.zero m)⟫_ℂ := rfl

/-- All weak derivative identities, imposed as the intersection of their continuous kernels. -/
def sobolevWeakGraph (m : ℕ) : Submodule ℂ (SobolevAmbient m) :=
  ⨅ β : SobolevMultiIndex m, ⨅ φ : CompactSchwartzTest, (sobolevWeakFunctional β φ).ker

lemma mem_sobolevWeakGraph_iff {m : ℕ} (g : SobolevAmbient m) :
    g ∈ sobolevWeakGraph m ↔ ∀ β : SobolevMultiIndex m, ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, g β⟫_ℂ = (-1 : ℂ) ^ β.degree *
        ⟪CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ),
          g (SobolevMultiIndex.zero m)⟫_ℂ := by
  simp [sobolevWeakGraph, sobolevWeakFunctional_apply, sub_eq_zero]

lemma isClosed_sobolevWeakGraph (m : ℕ) : IsClosed (sobolevWeakGraph m : Set (SobolevAmbient m)) := by
  simp only [sobolevWeakGraph, Submodule.coe_iInf]
  exact isClosed_iInter (fun β => isClosed_iInter (fun φ =>
    (sobolevWeakFunctional β φ).isClosed_ker))

/-- The represented complex weak Sobolev space. -/
abbrev SobolevWeakSpace (m : ℕ) := sobolevWeakGraph m

instance (m : ℕ) : CompleteSpace (SobolevWeakSpace m) :=
  (isClosed_sobolevWeakGraph m).completeSpace_coe

lemma sobolevWeakSpace_norm_sq (m : ℕ) (g : SobolevWeakSpace m) :
    ‖g‖ ^ 2 = ∑ β : SobolevMultiIndex m, ‖g.val β‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ g.val

lemma sobolevWeakSpace_zero_of_zeroth_zero {m : ℕ} (g : SobolevWeakSpace m)
    (hg : g.val (SobolevMultiIndex.zero m) = 0) : g = 0 := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  change g.val β = (0 : Spatial.OnePhonon)
  apply (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).eq_zero_of_inner_right ℂ
  intro φ
  have heq := (mem_sobolevWeakGraph_iff g.val).mp g.property β φ
  simpa [hg] using heq

/-- Weak derivatives of every admitted order are unique for a fixed zeroth coordinate. -/
lemma sobolevWeakSpace_zeroth_injective (m : ℕ) :
    Function.Injective (fun g : SobolevWeakSpace m => g.val (SobolevMultiIndex.zero m)) := by
  intro g h hzero
  apply sub_eq_zero.mp
  apply sobolevWeakSpace_zero_of_zeroth_zero
  change g.val (SobolevMultiIndex.zero m) - h.val (SobolevMultiIndex.zero m) = 0
  exact sub_eq_zero.mpr hzero

/-- Real-linear conjugation on the actual `L²` classes. -/
def sobolevL2Conjugation : Spatial.OnePhonon →L[ℝ] Spatial.OnePhonon :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

lemma sobolevL2Conjugation_ae (u : Spatial.OnePhonon) :
    sobolevL2Conjugation u =ᵐ[volume] fun x => star (u x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

/-- Coordinatewise fixed-conjugation equations, linear over the reals. -/
def sobolevRealityFunctional {m : ℕ} (β : SobolevMultiIndex m) :
    SobolevAmbient m →L[ℝ] Spatial.OnePhonon :=
  (sobolevL2Conjugation - ContinuousLinearMap.id ℝ Spatial.OnePhonon).comp
    (PiLp.proj 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon) β)

/-- The real weak Sobolev space is the fixed-conjugation part of the complex graph. -/
def sobolevRealWeakGraph (m : ℕ) : Submodule ℝ (SobolevAmbient m) :=
  (sobolevWeakGraph m).restrictScalars ℝ ⊓
    ⨅ β : SobolevMultiIndex m, (sobolevRealityFunctional β).ker

lemma mem_sobolevRealWeakGraph_iff {m : ℕ} (g : SobolevAmbient m) :
    g ∈ sobolevRealWeakGraph m ↔ g ∈ sobolevWeakGraph m ∧
      ∀ β : SobolevMultiIndex m, sobolevL2Conjugation (g β) = g β := by
  simp [sobolevRealWeakGraph, sobolevRealityFunctional, sub_eq_zero]

lemma isClosed_sobolevRealWeakGraph (m : ℕ) :
    IsClosed (sobolevRealWeakGraph m : Set (SobolevAmbient m)) := by
  simp only [sobolevRealWeakGraph, Submodule.coe_inf, Submodule.coe_iInf,
    Submodule.coe_restrictScalars]
  exact (isClosed_sobolevWeakGraph m).inter
    (isClosed_iInter (fun β => (sobolevRealityFunctional β).isClosed_ker))

abbrev SobolevRealWeakSpace (m : ℕ) := sobolevRealWeakGraph m

instance (m : ℕ) : CompleteSpace (SobolevRealWeakSpace m) :=
  (isClosed_sobolevRealWeakGraph m).completeSpace_coe

lemma sobolevRealWeakSpace_norm_sq (m : ℕ) (g : SobolevRealWeakSpace m) :
    ‖g‖ ^ 2 = ∑ β : SobolevMultiIndex m, ‖g.val β‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ g.val

end Spatial.Analysis
