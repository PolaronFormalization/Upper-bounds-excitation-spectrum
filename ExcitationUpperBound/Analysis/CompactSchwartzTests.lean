module
public import StrongCoupling.Spatial.Analysis.SmoothTestDensity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import ExcitationUpperBound.Analysis.SmoothConvolution

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace Spatial.Analysis

/-- The compactly supported Schwartz core used in the lower-bound blueprint. -/
abbrev CompactSchwartzTest :=
  {f : SchwartzMap Spatial.EuclideanSpace3 ℂ //
    HasCompactSupport (f : Spatial.EuclideanSpace3 → ℂ)}

namespace CompactSchwartzTest

/-- No completion or almost-everywhere quotient is taken in this conversion. -/
def toSmoothScalarTest (f : CompactSchwartzTest) : SmoothScalarTest :=
  ⟨f.val, f.val.smooth (⊤ : ℕ∞), f.property⟩

def ofSmoothScalarTest (f : SmoothScalarTest) : CompactSchwartzTest :=
  ⟨f.toSchwartzMap, f.compact⟩

@[simp] lemma toSmoothScalarTest_value (f : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) : f.toSmoothScalarTest.value x = f.val x := rfl

@[simp] lemma ofSmoothScalarTest_apply (f : SmoothScalarTest)
    (x : Spatial.EuclideanSpace3) : (ofSmoothScalarTest f).val x = f.value x := rfl

/-- The old smooth test carrier and the canonical Schwartz subtype agree literally as functions. -/
def smoothScalarTestEquiv : CompactSchwartzTest ≃ SmoothScalarTest where
  toFun := toSmoothScalarTest
  invFun := ofSmoothScalarTest
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv f := by
    cases f
    rfl

/-- Construct a compact Schwartz test from its pointwise smooth representative. -/
def ofFunction (f : Spatial.EuclideanSpace3 → ℂ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : CompactSchwartzTest :=
  ⟨hc.toSchwartzMap hs, hc⟩

@[simp] lemma ofFunction_apply (f : Spatial.EuclideanSpace3 → ℂ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Spatial.EuclideanSpace3) :
    (ofFunction f hs hc).val x = f x := rfl

def add (f g : CompactSchwartzTest) : CompactSchwartzTest :=
  ofFunction (fun x => f.val x + g.val x)
    ((f.val.smooth (⊤ : ℕ∞)).add (g.val.smooth (⊤ : ℕ∞))) (f.property.add g.property)

def smul (c : ℂ) (f : CompactSchwartzTest) : CompactSchwartzTest :=
  ofFunction (fun x => c * f.val x)
    (contDiff_const.mul (f.val.smooth (⊤ : ℕ∞)))
    (f.property.comp_left (g := fun z : ℂ => c * z) (by simp))

def conj (f : CompactSchwartzTest) : CompactSchwartzTest :=
  ofFunction (fun x => star (f.val x))
    (Complex.conjCLE.contDiff.comp (f.val.smooth (⊤ : ℕ∞)))
    (f.property.comp_left (g := fun z : ℂ => star z) (by simp))

def mul (f g : CompactSchwartzTest) : CompactSchwartzTest :=
  ofFunction (fun x => f.val x * g.val x)
    ((f.val.smooth (⊤ : ℕ∞)).mul (g.val.smooth (⊤ : ℕ∞))) f.property.mul_right

/-- Translation convention: `translate a f x = f (x - a)`. -/
def translate (a : Spatial.EuclideanSpace3) (f : CompactSchwartzTest) :
    CompactSchwartzTest :=
  ofFunction (fun x => f.val (x - a))
    ((f.val.smooth (⊤ : ℕ∞)).comp (contDiff_id.sub contDiff_const))
    (by simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
      f.property.comp_homeomorph (Homeomorph.addRight (-a)))

@[simp] lemma add_apply (f g : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (add f g).val x = f.val x + g.val x := rfl
@[simp] lemma smul_apply (c : ℂ) (f : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (smul c f).val x = c * f.val x := rfl
@[simp] lemma conj_apply (f : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (conj f).val x = star (f.val x) := rfl
@[simp] lemma mul_apply (f g : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (mul f g).val x = f.val x * g.val x := rfl
@[simp] lemma translate_apply (a : Spatial.EuclideanSpace3) (f : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) : (translate a f).val x = f.val (x - a) := rfl

lemma tsupport_add_subset (f g : CompactSchwartzTest) :
    tsupport (add f g).val ⊆ tsupport f.val ∪ tsupport g.val :=
  tsupport_add _ _

lemma tsupport_mul_subset_left (f g : CompactSchwartzTest) :
    tsupport (mul f g).val ⊆ tsupport f.val :=
  _root_.tsupport_mul_subset_left

lemma tsupport_mul_subset_right (f g : CompactSchwartzTest) :
    tsupport (mul f g).val ⊆ tsupport g.val :=
  _root_.tsupport_mul_subset_right

lemma tsupport_smul_subset (c : ℂ) (f : CompactSchwartzTest) :
    tsupport (smul c f).val ⊆ tsupport f.val :=
  _root_.tsupport_mul_subset_right

lemma tsupport_conj (f : CompactSchwartzTest) :
    tsupport (conj f).val = tsupport f.val := by
  change tsupport ((fun z : ℂ => star z) ∘ f.val) = tsupport f.val
  exact tsupport_comp_eq (by simp) _

lemma tsupport_translate (a : Spatial.EuclideanSpace3) (f : CompactSchwartzTest) :
    tsupport (translate a f).val = (fun x => x - a) ⁻¹' tsupport f.val := by
  change tsupport (fun x => f.val (x - a)) = _
  simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
    tsupport_comp_eq_preimage f.val (Homeomorph.addRight (-a))

/-- Directional differentiation is the restriction of the Schwartz derivative operator. -/
def directionalDerivative (v : Spatial.EuclideanSpace3) (f : CompactSchwartzTest) :
    CompactSchwartzTest :=
  ⟨LineDeriv.lineDerivOp v f.val,
    f.property.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset v f.val)⟩

lemma directionalDerivative_apply (v : Spatial.EuclideanSpace3) (f : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    (directionalDerivative v f).val x = fderiv ℝ f.val x v := rfl

lemma tsupport_directionalDerivative_subset (v : Spatial.EuclideanSpace3)
    (f : CompactSchwartzTest) :
    tsupport (directionalDerivative v f).val ⊆ tsupport f.val :=
  SchwartzMap.tsupport_lineDerivOp_subset v f.val

/-- The coordinate derivatives use the existing Euclidean momentum axes. -/
def coordinateDerivative (j : Fin 3) (f : CompactSchwartzTest) : CompactSchwartzTest :=
  directionalDerivative (momentumAxis j) f

lemma coordinateDerivative_apply (j : Fin 3) (f : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    (coordinateDerivative j f).val x = fderiv ℝ f.val x (momentumAxis j) := rfl

lemma tsupport_coordinateDerivative_subset (j : Fin 3) (f : CompactSchwartzTest) :
    tsupport (coordinateDerivative j f).val ⊆ tsupport f.val :=
  tsupport_directionalDerivative_subset _ _

/-- The canonical map into `Lᵖ` is the restriction of the existing Schwartz CLM. -/
def toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CompactSchwartzTest) :
    Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) :=
  SchwartzMap.toLpCLM ℂ ℂ p volume f.val

lemma continuous_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (toLp p) :=
  (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure Spatial.EuclideanSpace3)).continuous.comp
    continuous_subtype_val

lemma toLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CompactSchwartzTest) :
    toLp p f =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] f.val :=
  f.val.coeFn_toLp p volume

lemma toLp_two_eq_toL2 (f : CompactSchwartzTest) :
    toLp 2 f = f.toSmoothScalarTest.toL2 := by
  apply Lp.ext
  exact (toLp_ae 2 f).trans f.toSmoothScalarTest.toL2_ae.symm

lemma ofSmoothScalarTest_toLp_two (f : SmoothScalarTest) :
    toLp 2 (ofSmoothScalarTest f) = f.toL2 := by
  apply Lp.ext
  exact (toLp_ae 2 (ofSmoothScalarTest f)).trans f.toL2_ae.symm

end CompactSchwartzTest
end Spatial.Analysis
