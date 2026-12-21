module
public import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph
public import ExcitationUpperBound.Analysis.CompactTestDerivatives
public import ExcitationUpperBound.Analysis.LpTranslationOrbit

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace Spatial.Analysis

namespace CompactSchwartzTest

lemma toLp_translate (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) : toLp p (translate a φ) = lpTranslation p a (toLp p φ) := by
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae (toLp_ae p φ)
  filter_upwards [toLp_ae p (translate a φ), lpTranslation_ae p a (toLp p φ), hpull]
    with x ht hT hφ
  exact ht.trans (hφ.symm.trans hT.symm)

lemma coordinateDerivative_translate (j : Fin 3) (a : Spatial.EuclideanSpace3)
    (φ : CompactSchwartzTest) :
    coordinateDerivative j (translate a φ) = translate a (coordinateDerivative j φ) := by
  apply Subtype.ext
  ext x
  change fderiv ℝ (fun y => φ.val (y - a)) x (momentumAxis j) =
    fderiv ℝ φ.val (x - a) (momentumAxis j)
  rw [fderiv_comp_sub a]

lemma iteratedCoordinateDerivative_translate {n : ℕ} (j : Fin n → Fin 3)
    (a : Spatial.EuclideanSpace3) (φ : CompactSchwartzTest) :
    iteratedCoordinateDerivative j (translate a φ) =
      translate a (iteratedCoordinateDerivative j φ) := by
  apply Subtype.ext
  ext x
  simp only [iteratedCoordinateDerivative_apply, translate_apply]
  change iteratedFDeriv ℝ n (fun y => φ.val (y - a)) x
      (fun i => momentumAxis (j i)) =
    iteratedFDeriv ℝ n φ.val (x - a) (fun i => momentumAxis (j i))
  rw [iteratedFDeriv_comp_sub]

end CompactSchwartzTest

lemma sobolevTestDerivative_translate {m : ℕ} (β : SobolevMultiIndex m)
    (a : Spatial.EuclideanSpace3) (φ : CompactSchwartzTest) :
    sobolevTestDerivative β (CompactSchwartzTest.translate a φ) =
      CompactSchwartzTest.translate a (sobolevTestDerivative β φ) :=
  CompactSchwartzTest.iteratedCoordinateDerivative_translate _ _ _

/-- Translation shifts from the second inner-product argument to the first with opposite sign. -/
lemma lpTranslation_two_inner (a : Spatial.EuclideanSpace3) (u v : Spatial.OnePhonon) :
    ⟪u, lpTranslation 2 a v⟫_ℂ = ⟪lpTranslation 2 (-a) u, v⟫_ℂ := by
  have h := (lpTranslation 2 a).inner_map_map (lpTranslation 2 (-a) u) v
  rw [lpTranslation_neg_right] at h
  exact h

/-- Equivalence packaging for the existing translation, with its already verified inverse. -/
def lpTranslationTwoEquiv (a : Spatial.EuclideanSpace3) :
    Spatial.OnePhonon ≃ₗᵢ[ℂ] Spatial.OnePhonon :=
  LinearIsometryEquiv.ofSurjective (lpTranslation 2 a)
    (fun u => ⟨lpTranslation 2 (-a) u, lpTranslation_neg_right 2 a u⟩)

/-- Coordinatewise translation on the existing finite Hilbert product. -/
def sobolevAmbientTranslation (m : ℕ) (a : Spatial.EuclideanSpace3) :
    SobolevAmbient m ≃ₗᵢ[ℂ] SobolevAmbient m :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : SobolevMultiIndex m => lpTranslationTwoEquiv a)

@[simp] lemma sobolevAmbientTranslation_apply (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevAmbient m) (β : SobolevMultiIndex m) :
    sobolevAmbientTranslation m a g β = lpTranslation 2 a (g β) := rfl

/-- Every translated coordinate still satisfies precisely the original weak-derivative identities. -/
lemma sobolevAmbientTranslation_mem {m : ℕ} (a : Spatial.EuclideanSpace3)
    {g : SobolevAmbient m} (hg : g ∈ sobolevWeakGraph m) :
    sobolevAmbientTranslation m a g ∈ sobolevWeakGraph m := by
  apply (mem_sobolevWeakGraph_iff _).mpr
  intro β φ
  simp only [sobolevAmbientTranslation_apply]
  rw [lpTranslation_two_inner, lpTranslation_two_inner]
  have h := (mem_sobolevWeakGraph_iff g).mp hg β (CompactSchwartzTest.translate (-a) φ)
  rw [sobolevTestDerivative_translate, CompactSchwartzTest.toLp_translate,
    CompactSchwartzTest.toLp_translate] at h
  exact h

/-- The actual Sobolev graph is invariant under represented translations. -/
def sobolevTranslation (m : ℕ) (a : Spatial.EuclideanSpace3) :
    SobolevWeakSpace m →ₗᵢ[ℂ] SobolevWeakSpace m where
  toFun g := ⟨sobolevAmbientTranslation m a g.val, sobolevAmbientTranslation_mem a g.property⟩
  map_add' g h := by
    apply Subtype.ext
    exact (sobolevAmbientTranslation m a).map_add g.val h.val
  map_smul' c g := by
    apply Subtype.ext
    exact (sobolevAmbientTranslation m a).map_smul c g.val
  norm_map' g := (sobolevAmbientTranslation m a).norm_map g.val

@[simp] lemma sobolevTranslation_coordinate (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace m) (β : SobolevMultiIndex m) :
    (sobolevTranslation m a g).val β = lpTranslation 2 a (g.val β) := rfl

lemma sobolevTranslation_zeroth (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace m) :
    (sobolevTranslation m a g).val (SobolevMultiIndex.zero m) =
      lpTranslation 2 a (g.val (SobolevMultiIndex.zero m)) := rfl

lemma sobolevTranslation_norm (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace m) : ‖sobolevTranslation m a g‖ = ‖g‖ :=
  (sobolevTranslation m a).norm_map g

@[simp] lemma sobolevTranslation_zero (m : ℕ) (g : SobolevWeakSpace m) :
    sobolevTranslation m 0 g = g := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  exact lpTranslation_zero 2 (g.val β)

lemma sobolevTranslation_add (m : ℕ) (a b : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace m) :
    sobolevTranslation m a (sobolevTranslation m b g) = sobolevTranslation m (a + b) g := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  exact lpTranslation_add 2 a b (g.val β)

@[simp] lemma sobolevTranslation_neg_left (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace m) : sobolevTranslation m (-a) (sobolevTranslation m a g) = g := by
  rw [sobolevTranslation_add, neg_add_cancel, sobolevTranslation_zero]

@[simp] lemma sobolevTranslation_neg_right (m : ℕ) (a : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace m) : sobolevTranslation m a (sobolevTranslation m (-a) g) = g := by
  rw [sobolevTranslation_add, add_neg_cancel, sobolevTranslation_zero]

lemma continuous_sobolevAmbientTranslation_orbit (m : ℕ) (g : SobolevAmbient m) :
    Continuous (fun a => sobolevAmbientTranslation m a g) := by
  change Continuous (fun a => WithLp.toLp 2 (fun β : SobolevMultiIndex m =>
    lpTranslation 2 a (g β)))
  apply (PiLp.continuous_toLp 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)).comp
  apply continuous_pi
  intro β
  exact continuous_lpTranslation_orbit 2 (by norm_num) (g β)

/-- Finite-product continuity gives continuity in the exact Sobolev graph norm. -/
lemma continuous_sobolevTranslation_orbit (m : ℕ) (g : SobolevWeakSpace m) :
    Continuous (fun a => sobolevTranslation m a g) :=
  (continuous_sobolevAmbientTranslation_orbit m g.val).subtype_mk
    (fun a => sobolevAmbientTranslation_mem a g.property)

end Spatial.Analysis
