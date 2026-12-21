import ExcitationUpperBound.Pekar.Electron.ReducedElectronVectorForm
import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoffCommutator

/-! Bounded scalar Sobolev maps act on the actual Bochner weak H¹ graph.
The construction retains the original coordinates and their exact norms. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
variable {I H : Type*} [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def electronSobolevGraphSynthesis (b : HilbertBasis I ℂ H)
    (s : lp (fun _ : I => SobolevWeakSpace 1) 2) : ResidualElectronSobolevSpace H :=
  ⟨WithLp.toLp 2 (fun β => pekarResidualGraphComponent b.orthonormal s β), by
    apply (mem_residualElectronSobolevGraph _).mpr
    exact fun β φ v => pekarResidualGraphComponent_weak_identity b.orthonormal s β φ v⟩

theorem electronSobolevGraphSynthesis_coordinates (b : HilbertBasis I ℂ H)
    (s : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    residualElectronGraphCoordinates b (electronSobolevGraphSynthesis b s)=s := by
  apply lp.ext
  funext i
  apply sobolevWeakSpace_zeroth_injective 1
  change (residualElectronGraphCoordinates b (electronSobolevGraphSynthesis b s) i).val
    (SobolevMultiIndex.zero 1)=(s i).val (SobolevMultiIndex.zero 1)
  rw [residualElectronGraphCoordinates_coordinate]
  change (electronCoefficientUnitary b).symm
    (electronCoefficientUnitary b (pekarResidualSobolevCoordinates s (SobolevMultiIndex.zero 1))) i = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem electronSobolevGraphSynthesis_norm (b : HilbertBasis I ℂ H)
    (s : lp (fun _ : I => SobolevWeakSpace 1) 2) :
    ‖electronSobolevGraphSynthesis b s‖=‖s‖ := by
  rw [← residualElectronGraphCoordinates_norm b,electronSobolevGraphSynthesis_coordinates]

theorem residualElectronGraphCoordinates_injective (b : HilbertBasis I ℂ H) :
    Function.Injective (residualElectronGraphCoordinates b) := by
  intro G K h
  apply Subtype.ext
  apply PiLp.ext
  intro β
  rw [← residualElectronGraphCoordinates_component b G β,
    ← residualElectronGraphCoordinates_component b K β,h]

def electronSobolevGraphMap (b : HilbertBasis I ℂ H)
    (T : SobolevWeakSpace 1 →L[ℂ] SobolevWeakSpace 1)
    (G : ResidualElectronSobolevSpace H) : ResidualElectronSobolevSpace H :=
  electronSobolevGraphSynthesis b (hilbertSumMap T (residualElectronGraphCoordinates b G))

theorem electronSobolevGraphMap_coordinates (b : HilbertBasis I ℂ H)
    (T : SobolevWeakSpace 1 →L[ℂ] SobolevWeakSpace 1)
    (G : ResidualElectronSobolevSpace H) :
    residualElectronGraphCoordinates b (electronSobolevGraphMap b T G)=
      hilbertSumMap T (residualElectronGraphCoordinates b G) :=
  electronSobolevGraphSynthesis_coordinates b _

theorem electronSobolevGraphMap_norm_le (b : HilbertBasis I ℂ H)
    (T : SobolevWeakSpace 1 →L[ℂ] SobolevWeakSpace 1)
    (G : ResidualElectronSobolevSpace H) :
    ‖electronSobolevGraphMap b T G‖≤‖T‖*‖G‖ := by
  rw [electronSobolevGraphMap,electronSobolevGraphSynthesis_norm]
  have hnorm : ‖hilbertSumMap (J := I) T‖≤‖T‖ :=
    lp.norm_mapCLM_le 2 (fun _ : I => T) (norm_nonneg T) (fun _ => le_rfl)
  exact ((hilbertSumMap T).le_opNorm _).trans
    (by simpa only [residualElectronGraphCoordinates_norm] using
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg (residualElectronGraphCoordinates b G)))

set_option maxHeartbeats 1000000 in
theorem electronSobolevGraphMap_amplification (b : HilbertBasis I ℂ H)
    (T : SobolevWeakSpace 1 →L[ℂ] SobolevWeakSpace 1)
    (A : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronSobolevGraphMap b T (electronSobolevAmplification b A F)=
      electronSobolevAmplification b (T.comp A) F := by
  apply residualElectronGraphCoordinates_injective b
  rw [electronSobolevGraphMap_coordinates,
    residualElectronGraphCoordinates_amplification b A F,
    residualElectronGraphCoordinates_amplification b (T.comp A) F]
  rfl

theorem electronSobolevGraphMap_cutoff_zeroth (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (G : ResidualElectronSobolevSpace H) :
    (electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) G).val (SobolevMultiIndex.zero 1)=
      electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (G.val (SobolevMultiIndex.zero 1)) := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  change (electronCoefficientUnitary b).symm
      ((electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) G).val (SobolevMultiIndex.zero 1)) i = _
  rw [← residualElectronGraphCoordinates_coordinate,electronSobolevGraphMap_coordinates,
    hilbertSumMap_apply,sobolevCutoffOperator_zeroth]
  exact congrArg (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
    (residualElectronGraphCoordinates_coordinate b G i (SobolevMultiIndex.zero 1)) |>.trans
      (electronOperatorAmplification_coordinates b _ _ i).symm

theorem electronSobolevGraphMap_cutoff_first (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (G : ResidualElectronSobolevSpace H) (j : Fin 3) :
    (electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) G).val (sobolevFirstIndex j)=
      electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (G.val (sobolevFirstIndex j)) +
      electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
        (G.val (SobolevMultiIndex.zero 1)) := by
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  change (electronCoefficientUnitary b).symm
      ((electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) G).val (sobolevFirstIndex j)) i = _
  rw [← residualElectronGraphCoordinates_coordinate,electronSobolevGraphMap_coordinates,
    hilbertSumMap_apply,sobolevCutoffOperator_first]
  simp only [residualElectronGraphCoordinates_coordinate,map_add,lp.coeFn_add,
    Pi.add_apply,electronOperatorAmplification_coordinates]

end Spatial.Analysis
