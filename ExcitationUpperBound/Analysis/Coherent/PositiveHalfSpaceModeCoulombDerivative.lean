import ExcitationUpperBound.Analysis.Potential.CoulombDerivativeFormula
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierMultipliers

/-! The exact Coulomb derivative commutation needed for translation modes.
Only densities and admitted derivatives in L¹ are used in the inverse
integrals; no L² Coulomb potential is asserted. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private lemma inverse_integral_real_smul (c : ℝ)
    (f : Spatial.EuclideanSpace3 → ℂ) (x : Spatial.EuclideanSpace3) :
    physicalFourierInvIntegral (fun k => c • f k) x = c • physicalFourierInvIntegral f x := by
  unfold physicalFourierInvIntegral
  have he (k : Spatial.EuclideanSpace3) :
      physicalPhase (-x) k • (c • f k) = c • (physicalPhase (-x) k • f k) := smul_comm _ _ _
  simp_rw [he, integral_smul]
  exact smul_comm _ _ _

/-- An admitted actual weak derivative commutes with the ordinary Coulomb
potential when both source functions have the required ordinary integrals. -/
theorem coulombPotential_coordinate_eq_coordinatePotential {m : ℕ}
    (g : SobolevWeakSpace m) (β : SobolevMultiIndex m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (SobolevMultiIndex.zero m)) 3 volume)
    (hd1 : Integrable (g.val β) volume) (hd3 : MemLp (g.val β) 3 volume) :
    coordinateWordDerivative β.word (coulombPotential (g.val (SobolevMultiIndex.zero m))) =
      coulombPotential (g.val β) := by
  have hF : physicalFourierIntegral (g.val β) =ᵐ[volume] (fun k =>
      sobolevFourierMonomial β k * physicalFourierIntegral (g.val (SobolevMultiIndex.zero m)) k) := by
    have hdF := physicalFourierIntegral_compat (g.val β) hd1 (Lp.memLp _)
    have hzF := physicalFourierIntegral_compat (g.val (SobolevMultiIndex.zero m)) h1 (Lp.memLp _)
    simp only [Lp.toLp_coeFn] at hdF hzF
    filter_upwards [hdF, hzF,
      sobolevWeakSpace_fourier_ae g β] with k hd hzero hgraph
    rw [hd, hzero]
    exact hgraph
  rw [coulombPotential_coordinateWordDerivative g h1 h3 β]
  funext x
  rw [coulombPotential_eq_fourierInvIntegral (g.val β) hd1 (Lp.memLp _) hd3 x,
    ← inverse_integral_real_smul]
  unfold physicalFourierInvIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [hF] with k hk
  rw [hk]
  apply congrArg (fun z : ℂ => physicalPhase (-x) k • z)
  simp only [Complex.real_smul]
  ring

end Spatial.Analysis
