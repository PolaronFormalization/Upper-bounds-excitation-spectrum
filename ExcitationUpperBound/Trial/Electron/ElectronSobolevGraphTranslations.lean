import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphMaps
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslationLipschitz

/-! Positive electron translations on the original vector H¹ graph,
including the quantitative L² first-difference bound. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Spatial.Analysis
variable {I H : Type*} [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def electronSobolevTranslation (b : HilbertBasis I ℂ H) (y : Spatial.EuclideanSpace3)
    (G : ResidualElectronSobolevSpace H) : ResidualElectronSobolevSpace H :=
  electronSobolevGraphMap b (sobolevTranslation 1 (-y)).toContinuousLinearMap G

theorem electronSobolevTranslation_component (b : HilbertBasis I ℂ H)
    (y : Spatial.EuclideanSpace3) (G : ResidualElectronSobolevSpace H)
    (β : SobolevMultiIndex 1) :
    (electronSobolevTranslation b y G).val β=electronTranslationL2 y (G.val β) := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  change (electronCoefficientUnitary b).symm
    ((electronSobolevTranslation b y G).val β) i = _
  rw [← residualElectronGraphCoordinates_coordinate]
  change (residualElectronGraphCoordinates b
    (electronSobolevGraphMap b (sobolevTranslation 1 (-y)).toContinuousLinearMap G) i).val β = _
  rw [electronSobolevGraphMap_coordinates,hilbertSumMap_apply]
  change lpTranslation 2 (-y) ((residualElectronGraphCoordinates b G i).val β)=_
  rw [residualElectronGraphCoordinates_coordinate,electronTranslationL2_coordinates]

theorem electronSobolevTranslation_norm (b : HilbertBasis I ℂ H)
    (y : Spatial.EuclideanSpace3) (G : ResidualElectronSobolevSpace H) :
    ‖electronSobolevTranslation b y G‖=‖G‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [residualElectronSobolevSpace_norm_sq,residualElectronSobolevSpace_norm_sq]
  simp only [electronSobolevTranslation_component,LinearIsometry.norm_map]

theorem residualElectronSobolev_translation_norm_sub_le (b : HilbertBasis I ℂ H)
    (G : ResidualElectronSobolevSpace H) (y : Spatial.EuclideanSpace3) :
    ‖electronTranslationL2 y (G.val (SobolevMultiIndex.zero 1))-G.val (SobolevMultiIndex.zero 1)‖≤
      3*‖G‖*‖y‖ := by
  let s := residualElectronGraphCoordinates b G
  have hcoord (i : I) :
      ‖(electronCoefficientUnitary b).symm
        (electronTranslationL2 y (G.val (SobolevMultiIndex.zero 1))-G.val (SobolevMultiIndex.zero 1)) i‖≤
        ‖(((3*‖y‖ : ℝ) : ℂ) • s) i‖ := by
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply,electronTranslationL2_coordinates,
      ← residualElectronGraphCoordinates_coordinate,lp.coeFn_smul,Pi.smul_apply,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0≤3*‖y‖)]
    change ‖lpTranslation 2 (-y) ((s i).val (SobolevMultiIndex.zero 1))-
      (s i).val (SobolevMultiIndex.zero 1)‖≤(3*‖y‖)*‖s i‖
    have hsum : (∑ j : Fin 3,‖(s i).val (sobolevFirstIndex j)‖)≤3*‖s i‖ := by
      calc
        _ ≤ ∑ _j : Fin 3,‖s i‖ := Finset.sum_le_sum fun j _ => PiLp.norm_apply_le (s i).val _
        _ = _ := by simp
    have ht := (lpTranslation_sobolev_norm_sub_le (s i) (-y)).trans
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
    simpa only [norm_neg,mul_assoc,mul_comm ‖y‖,mul_left_comm] using ht
  have h := lp.norm_mono (by norm_num : (2:ℝ≥0∞)≠0) hcoord
  rw [LinearIsometryEquiv.norm_map,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0≤3*‖y‖)] at h
  change _≤(3*‖y‖)*‖residualElectronGraphCoordinates b G‖ at h
  rw [residualElectronGraphCoordinates_norm] at h
  exact h.trans_eq (by ring)

end Spatial.Analysis
