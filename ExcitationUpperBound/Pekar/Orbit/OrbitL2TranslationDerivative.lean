import ExcitationUpperBound.Pekar.Orbit.OrbitPhaseDerivative
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneFourierNorm

/-! Spatial translation derivatives of actual H¹ vectors in the original
L² norm, with generator minus the corresponding weak derivative. The
coordinate-moment dominated-convergence theorem is reused from PhaseDerivative. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma phaseAt_eq_modulation (u : Spatial.OnePhonon) (x : Spatial.EuclideanSpace3) :
    phaseAt u x = modulation x u := by
  apply Lp.ext
  filter_upwards [phaseAt_ae u x, modulation_ae x u] with k hk hl
  rw [hk, hl]
  change physicalPhase k x * u k = physicalPhase x k * u k
  have he : physicalPhase k x = physicalPhase x k := by
    unfold physicalPhase
    rw [real_inner_comm x k]
  rw [he]

lemma physicalFourier_lpTranslation_eq_phaseAt (a : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    physicalFourierUnitary (lpTranslation 2 a u) = phaseAt (physicalFourierUnitary u) a := by
  change physicalFourierUnitary (translation a u) = _
  rw [physicalFourier_translation, phaseAt_eq_modulation]

private lemma orbit_first_fourier_coefficient (u : SobolevWeakSpace 1) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ) * physicalFourierUnitary
      (u.val (SobolevMultiIndex.zero 1)) k) 2 (volume : Measure Spatial.EuclideanSpace3)) :
    phaseAxisCoefficient (physicalFourierUnitary (u.val (SobolevMultiIndex.zero 1))) j hj =
      physicalFourierUnitary (-u.val (sobolevFirstIndex j)) := by
  have hfirst (k : Spatial.EuclideanSpace3) :
      sobolevFourierMonomial (sobolevFirstIndex j) k = Complex.I * (k j : ℂ) := by
    classical
    simp [sobolevFourierMonomial, sobolevFirstIndex_apply]
  have hneg : physicalFourierUnitary (-u.val (sobolevFirstIndex j)) =
      -physicalFourierUnitary (u.val (sobolevFirstIndex j)) :=
    physicalFourierUnitary.toLinearIsometry.map_neg _
  rw [hneg]
  apply Lp.ext
  filter_upwards [phaseAxisCoefficient_ae (physicalFourierUnitary
      (u.val (SobolevMultiIndex.zero 1))) j hj,
    Lp.coeFn_neg (physicalFourierUnitary (u.val (sobolevFirstIndex j))),
    sobolevWeakSpace_fourier_ae u (sobolevFirstIndex j)] with k hc hn hf
  change (-physicalFourierUnitary (u.val (sobolevFirstIndex j))) k =
    -physicalFourierUnitary (u.val (sobolevFirstIndex j)) k at hn
  have hf' : physicalFourierUnitary (u.val (sobolevFirstIndex j)) k =
      (Complex.I * (k j : ℂ)) * physicalFourierUnitary (u.val (SobolevMultiIndex.zero 1)) k := by
    simpa only [hfirst] using hf
  rw [hc, hn, hf']
  unfold phaseAxisCoefficientRep phaseLineCoefficient
  simp only [Complex.ofReal_neg]
  ring

/-- Translation in the +e_j parameter direction has derivative −∂_j u.
The derivative is in L² and uses the actual original weak coordinate. -/
theorem lpTranslation_sobolev_axis_hasDerivAt (u : SobolevWeakSpace 1)
    (j : Fin 3) (a : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • momentumAxis j)
      (u.val (SobolevMultiIndex.zero 1)))
      (-lpTranslation 2 a (u.val (sobolevFirstIndex j))) 0 := by
  let U := u.val (SobolevMultiIndex.zero 1)
  have hj : MemLp (fun k => (k j : ℂ) * physicalFourierUnitary U k) 2
      (volume : Measure Spatial.EuclideanSpace3) := by
    simpa only [sobolevCoordinateMonomial_firstIndex] using
      memLp_sobolevCoordinateMoment_of_graph u (sobolevFirstIndex j)
  have hd := phaseAt_axis_hasDerivAt (physicalFourierUnitary U) j hj a
  let L : Spatial.OnePhonon →L[ℝ] Spatial.OnePhonon :=
    ((physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hd
  have hfun : (fun t : ℝ => L (phaseAt (physicalFourierUnitary U) (a + t • momentumAxis j))) =
      fun t => lpTranslation 2 (a + t • momentumAxis j) U := by
    funext t
    change physicalFourierUnitary.symm (phaseAt (physicalFourierUnitary U)
      (a + t • momentumAxis j)) = _
    rw [← physicalFourier_lpTranslation_eq_phaseAt]
    exact physicalFourierUnitary.symm_apply_apply _
  have hval : L (phaseAt (phaseAxisCoefficient (physicalFourierUnitary U) j hj) a) =
      -lpTranslation 2 a (u.val (sobolevFirstIndex j)) := by
    rw [orbit_first_fourier_coefficient u j hj]
    change physicalFourierUnitary.symm
      (phaseAt (physicalFourierUnitary (-u.val (sobolevFirstIndex j))) a) = _
    rw [← physicalFourier_lpTranslation_eq_phaseAt, physicalFourierUnitary.symm_apply_apply]
    exact (lpTranslation 2 a).map_neg _
  change HasDerivAt (fun t : ℝ => L (phaseAt (physicalFourierUnitary U)
    (a + t • momentumAxis j))) (L (phaseAt (phaseAxisCoefficient (physicalFourierUnitary U) j hj) a)) 0 at h
  rw [hfun, hval] at h
  exact h

end Spatial.Analysis
