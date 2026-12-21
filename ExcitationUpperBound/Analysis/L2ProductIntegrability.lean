import StrongCoupling.Spatial.Fock.Amplification
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Products of actual Bochner L² functions in L¹

The map is defined on existing almost-everywhere classes and satisfies the
ordinary Hölder bound. Restriction to a finite-measure set is a special
case, used to transfer compactly supported electron derivatives from L²
to L¹.
-/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Bosons
open scoped ENNReal

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (μ : Measure X)

theorem l2Product_integrable (f : Lp ℂ 2 μ) (F : Lp H 2 μ) :
    Integrable (fun x => f x • F x) μ := by
  apply (normProduct_integrable μ f F).mono'
    ((Lp.memLp f).aestronglyMeasurable.smul (Lp.memLp F).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => (norm_smul (f x) (F x)).le)

/-- Multiplication by a scalar L² function, with its true Bochner L¹ output. -/
def l2ProductL1Value (f : Lp ℂ 2 μ) (F : Lp H 2 μ) : Lp H 1 μ :=
  (memLp_one_iff_integrable.mpr (l2Product_integrable μ f F)).toLp (fun x => f x • F x)

theorem l2ProductL1Value_ae (f : Lp ℂ 2 μ) (F : Lp H 2 μ) :
    l2ProductL1Value μ f F =ᵐ[μ] fun x => f x • F x :=
  MemLp.coeFn_toLp _

private def l2ProductL1Linear (f : Lp ℂ 2 μ) : Lp H 2 μ →ₗ[ℂ] Lp H 1 μ where
  toFun := l2ProductL1Value μ f
  map_add' F G := by
    apply Lp.ext
    filter_upwards [l2ProductL1Value_ae μ f (F + G), Lp.coeFn_add F G,
      Lp.coeFn_add (l2ProductL1Value μ f F) (l2ProductL1Value μ f G),
      l2ProductL1Value_ae μ f F, l2ProductL1Value_ae μ f G] with x hleft hadd hright hF hG
    rw [hleft, hadd, Pi.add_apply, smul_add, hright, Pi.add_apply, hF, hG]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [l2ProductL1Value_ae μ f (c • F), Lp.coeFn_smul c F,
      Lp.coeFn_smul c (l2ProductL1Value μ f F), l2ProductL1Value_ae μ f F]
      with x hleft hsmul hright hF
    simp only [RingHom.id_apply]
    rw [hleft, hsmul, Pi.smul_apply, hright, Pi.smul_apply, hF]
    exact smul_comm _ _ _

theorem l2ProductL1Value_norm_le (f : Lp ℂ 2 μ) (F : Lp H 2 μ) :
    ‖l2ProductL1Value μ f F‖ ≤ ‖f‖ * ‖F‖ := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, ‖f x‖ * ‖F x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [l2ProductL1Value_ae μ f F] with x hx
      rw [hx, norm_smul]
    _ ≤ _ := normProduct_integral_le μ f F

def l2ProductL1 (f : Lp ℂ 2 μ) : Lp H 2 μ →L[ℂ] Lp H 1 μ :=
  (l2ProductL1Linear μ f).mkContinuous ‖f‖ (l2ProductL1Value_norm_le μ f)

theorem l2ProductL1_ae (f : Lp ℂ 2 μ) (F : Lp H 2 μ) :
    l2ProductL1 μ f F =ᵐ[μ] fun x => f x • F x :=
  l2ProductL1Value_ae μ f F

theorem l2ProductL1_norm_le (f : Lp ℂ 2 μ) :
    ‖l2ProductL1 (H := H) μ f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  exact l2ProductL1Value_norm_le μ f

/-- Restriction followed by zero extension, as a map from L² to L¹. -/
def finiteSetL2ToL1 (s : Set X) (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
    Lp H 2 μ →L[ℂ] Lp H 1 μ :=
  l2ProductL1 μ (indicatorConstLp 2 hs hf (1 : ℂ))

theorem finiteSetL2ToL1_ae (s : Set X) (hs : MeasurableSet s) (hf : μ s ≠ ∞)
    (F : Lp H 2 μ) :
    finiteSetL2ToL1 μ s hs hf F =ᵐ[μ] s.indicator F := by
  filter_upwards [l2ProductL1_ae μ (indicatorConstLp 2 hs hf (1 : ℂ)) F,
    indicatorConstLp_coeFn (p := 2) (μ := μ) (s := s) (hs := hs) (hμs := hf) (c := (1 : ℂ))]
    with x hprod hconst
  change finiteSetL2ToL1 μ s hs hf F x = _ at hprod
  rw [hprod, hconst]
  by_cases hx : x ∈ s <;> simp [hx]

end Spatial.Analysis
