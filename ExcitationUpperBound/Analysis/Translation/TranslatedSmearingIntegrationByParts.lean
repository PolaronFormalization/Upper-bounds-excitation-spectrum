import StrongCoupling.Spatial.Energy.FullSpaceMomentumProductCore
import ExcitationUpperBound.Analysis.LpTranslations

/-! The translated-smearing divergence identity tested by any bounded
real-linear functional. This permits arbitrary bounded one-phonon operators
and electron shifts without differentiating those operators. -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem translatedSmearingFunctional_continuous
    (F : Spatial.OnePhonon →L[ℝ] ℂ) (y : Spatial.EuclideanSpace3)
    (g : Spatial.OnePhonon) :
    Continuous (fun x : Spatial.EuclideanSpace3 => F (lpTranslation 2 (x+y) g)) := by
  have ht : Continuous (fun a : Spatial.EuclideanSpace3 => lpTranslation 2 a g) :=
    Continuous.comp
      (g := fun p : Spatial.EuclideanSpace3 × Spatial.OnePhonon => lpTranslation 2 p.1 p.2)
      (f := fun a : Spatial.EuclideanSpace3 => (a,g))
      (continuous_lpTranslation 2 (by norm_num)) (continuous_id.prodMk continuous_const)
  exact F.continuous.comp (ht.comp (continuous_id.add continuous_const))

theorem translatedSmearingFunctional_hasLineDerivAt
    (F : Spatial.OnePhonon →L[ℝ] ℂ) (y : Spatial.EuclideanSpace3)
    (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    HasLineDerivAt ℝ
      (fun x => F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))))
      (-F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))) x (StrongCoupling.Analysis.Sobolev.axis j) := by
  change HasDerivAt
    (fun q : ℝ => F (lpTranslation 2 ((x + q • StrongCoupling.Analysis.Sobolev.axis j)+y)
      (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))))
    (-F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))) 0
  have h := F.hasFDerivAt.comp_hasDerivAt 0
    (StrongCoupling.Pekar.lpTranslation_sobolev_axis_hasDerivAt γ j (x+y))
  rw [map_neg] at h
  convert h using 1
  funext q
  congr 2
  abel

theorem translatedSmearingFunctional_integration_by_parts
    (F : Spatial.OnePhonon →L[ℝ] ℂ) (y : Spatial.EuclideanSpace3)
    (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (φ : CompactSchwartzTest) :
    (∫ x, φ.val x * F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))) =
    ∫ x, (CompactSchwartzTest.coordinateDerivative j φ).val x *
      F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
  let f := fun x => F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
  let d := fun x => F (lpTranslation 2 (x+y) (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)))
  have hf : Continuous f := translatedSmearingFunctional_continuous F y _
  have hd : Continuous d := translatedSmearingFunctional_continuous F y _
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun x => φ.val x) (f' := fun x => (CompactSchwartzTest.coordinateDerivative j φ).val x)
    (g := f) (g' := fun x => -d x) (v := StrongCoupling.Analysis.Sobolev.axis j)
    (((CompactSchwartzTest.coordinateDerivative j φ).val.continuous.mul hf).integrable_of_hasCompactSupport
      (CompactSchwartzTest.coordinateDerivative j φ).property.mul_right)
    ((φ.val.continuous.mul hd.neg).integrable_of_hasCompactSupport φ.property.mul_right)
    ((φ.val.continuous.mul hf).integrable_of_hasCompactSupport φ.property.mul_right)
    (fun x _ => ((φ.val.smooth 1).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
    (fun x _ => translatedSmearingFunctional_hasLineDerivAt F y γ j x)
  simp only [ContinuousLinearMap.mul_apply', mul_neg, integral_neg] at h
  exact neg_injective h

/-- The finite-band identity survives every bounded real-linear smearing
functional, including an annihilation pairing after a bounded field map. -/
theorem translatedSmearingFunctional_band_integration_by_parts
    (F : Spatial.OnePhonon →L[ℝ] ℂ) (y : Spatial.EuclideanSpace3)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) (φ : CompactSchwartzTest) :
    (∫ x, φ.val x * F (lpTranslation 2 (x+y)
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) -
        physicalInverseNormCutoffSmearing c L hL))) =
    ∑ j : Fin 3, ∫ x, (CompactSchwartzTest.coordinateDerivative j φ).val x *
      F (lpTranslation 2 (x+y) (inverseNormCutoffDivergenceField c L M hL j)) := by
  let d (j : Fin 3) := (inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex j)
  have hi (j : Fin 3) : Integrable
      (fun x => φ.val x * F (lpTranslation 2 (x+y) (d j))) volume :=
    (φ.val.continuous.mul (translatedSmearingFunctional_continuous F y (d j))).integrable_of_hasCompactSupport
      φ.property.mul_right
  calc
    _ = ∫ x, ∑ j : Fin 3, φ.val x * F (lpTranslation 2 (x+y) (d j)) := by
      rw [← inverseNormCutoffDivergence_sum c L M hL hLM]
      congr 1
      funext x
      simp only [map_sum, Finset.mul_sum, d]
    _ = ∑ j : Fin 3, ∫ x, φ.val x * F (lpTranslation 2 (x+y) (d j)) :=
      integral_finsetSum _ (fun j _ => hi j)
    _ = _ := Finset.sum_congr rfl (fun j _ => by
      simpa only [d, inverseNormCutoffDivergenceSobolev_zeroth] using
        translatedSmearingFunctional_integration_by_parts F y
          (inverseNormCutoffDivergenceSobolev c L M hL j) j φ)

end Spatial.Analysis
