import ExcitationUpperBound.Pekar.Orbit.OrbitActionContinuity
import ExcitationUpperBound.Pekar.Minimizers.CenteredReference
import StrongCoupling.Spatial.Analysis.PhaseDerivative

/-! The phase generator of the actual orbit action in the original H¹
norm. No differentiability of a merely H¹ spatial representative is used. -/
noncomputable section
open scoped Topology
namespace Spatial.Analysis

/-- The exact phase-coordinate derivative at every orbit parameter. -/
theorem pekarOrbitAction_phase_hasDerivAt (u : SobolevWeakSpace 1)
    (a : Spatial.EuclideanSpace3) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => pekarOrbitAction (t, a) u)
      (pekarOrbitAction (θ, a) (Complex.I • u)) θ := by
  have hp := scalarLinePhase_hasDerivAt (-1) θ
  have hfun : scalarLinePhase (-1) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
    funext t
    simp only [scalarLinePhase, neg_neg, one_mul]
  rw [hfun] at hp
  have hphase : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
    simpa only [phaseLineCoefficient, neg_neg, one_mul,
      Complex.ofReal_one] using hp
  have hd := hphase.smul_const (sobolevTranslation 1 a u)
  change HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • sobolevTranslation 1 a u)
    (pekarOrbitAction (θ, a) (Complex.I • u)) θ
  convert hd using 1
  unfold pekarOrbitAction
  rw [(sobolevTranslation 1 a).map_smul, smul_smul]

/-- The source phase generator v₀=iψ for the single chosen centered graph. -/
theorem pekarCenteredMinimizer_phase_hasDerivAt :
    HasDerivAt (fun t : ℝ => pekarOrbitAction (t, 0) pekarCenteredMinimizer)
      (Complex.I • pekarCenteredMinimizer) 0 := by
  simpa only [pekarOrbitAction, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, sobolevTranslation_zero] using
      pekarOrbitAction_phase_hasDerivAt pekarCenteredMinimizer 0 0

end Spatial.Analysis
