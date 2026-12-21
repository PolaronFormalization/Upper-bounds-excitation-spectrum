import ExcitationUpperBound.Analysis.Potential.CoulombDerivativeRepresentatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevHighOrderLpThree

/-! The exact classical derivative formula for the Coulomb inverse integral.
The zero-mass symbol is used only in L¹, never as an L² Fourier class. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private lemma physicalFourierInvIntegral_real_smul (c : ℝ)
    (f : Spatial.EuclideanSpace3 → ℂ) (x : Spatial.EuclideanSpace3) :
    physicalFourierInvIntegral (fun k => c • f k) x =
      c • physicalFourierInvIntegral f x := by
  unfold physicalFourierInvIntegral
  have he (k : Spatial.EuclideanSpace3) :
      physicalPhase (-x) k • (c • f k) =
        c • (physicalPhase (-x) k • f k) := smul_comm _ _ _
  simp_rw [he, integral_smul]
  exact smul_comm _ _ _

/-- All admitted ordinary coordinate derivatives are the inverse integrals
of their exact physical Fourier monomials. -/
theorem coulombPotential_coordinateWordDerivative {m : ℕ} (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (SobolevMultiIndex.zero m)) 3 volume)
    (β : SobolevMultiIndex m) :
    coordinateWordDerivative β.word
      (coulombPotential (g.val (SobolevMultiIndex.zero m))) =
      physicalFourierInvIntegral (fun k => sobolevFourierMonomial β k *
        ((4 * Real.pi : ℝ) • (((‖k‖⁻¹) ^ 2 : ℝ) •
          physicalFourierIntegral (g.val (SobolevMultiIndex.zero m)) k))) := by
  let ρ : Spatial.EuclideanSpace3 → ℂ := g.val (SobolevMultiIndex.zero m)
  let w : Spatial.EuclideanSpace3 → ℂ :=
    fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k
  let b : Spatial.EuclideanSpace3 → ℂ := fun k => (4 * Real.pi : ℝ) • w k
  have hw : Integrable w volume :=
    integrable_inverse_sq_physicalFourierIntegral ρ h1 (Lp.memLp _)
  have hb : Integrable b volume := by
    simpa only [b, Complex.real_smul] using
      (hw.const_mul (((4 * Real.pi : ℝ) : ℂ)))
  have hm : ∀ j : ℕ, j ≤ m → Integrable (fun k => ‖k‖ ^ j * ‖b k‖) volume := by
    intro j hj
    have h := (integrable_coulombFourier_norm_moment hj g h1).const_mul (4 * Real.pi : ℝ)
    convert h using 1
    funext k
    change ‖k‖ ^ j * ‖(4 * Real.pi : ℝ) • w k‖ =
      (4 * Real.pi : ℝ) * (‖k‖ ^ j * ‖w k‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
    ring
  have he : coulombPotential ρ = physicalFourierInvIntegral b := by
    funext x
    rw [coulombPotential_eq_fourierInvIntegral ρ h1 (Lp.memLp _) h3 x]
    exact (physicalFourierInvIntegral_real_smul (4 * Real.pi) w x).symm
  rw [he]
  have hmβ : ∀ j : ℕ, j ≤ β.word.length →
      Integrable (fun k => ‖k‖ ^ j * ‖b k‖) volume := by
    intro j hj
    exact hm j ((hj.trans_eq β.word_length).trans β.property)
  rw [coordinateWordDerivative_physicalFourierInvIntegral β.word b hb hmβ]
  congr 1
  funext k
  rw [fourierCoordinateWord_sobolev]

/-- The blueprint application needs no separate L³ hypothesis for H^(r+2). -/
theorem coulombPotential_contDiff_of_highSobolev {r : ℕ}
    (g : SobolevWeakSpace (r + 2))
    (h1 : Integrable (g.val (SobolevMultiIndex.zero (r + 2))) volume) :
    ContDiff ℝ (r + 2)
      (coulombPotential (g.val (SobolevMultiIndex.zero (r + 2)))) :=
  coulombPotential_contDiff_of_sobolev g h1 (sobolevHighOrder_memLp_three g)

end Spatial.Analysis
