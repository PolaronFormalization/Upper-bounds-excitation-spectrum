import ExcitationUpperBound.Pekar.AllDerivativeExponentialDecay
import ExcitationUpperBound.Pekar.Decay.ExponentialMoments

/-! Full blueprint `lem:v4-exponential` for the original positive real
normalized Pekar minimizer and its same ordinary Yukawa representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Every coordinate-word derivative has the same arbitrary exponent below
the true Yukawa mass, and every polynomial square moment is finite. -/
theorem pekar_real_minimizer_exponential_decay (f : SobolevRealWeakSpace 1)
    (hmass : ‖f.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex f) =
      pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (f.val (SobolevMultiIndex.zero 1) x).re)
    {a : ℝ} (ha : 0 < a)
    (haμ : a < Real.sqrt (-3 * pekarMassEnergy 1)) :
    (∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : Spatial.EuclideanSpace3,
        ‖coordinateWordDerivative w
            (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex f)) x‖ ≤
          B * Real.exp (-a * ‖x‖)) ∧
    ∀ n : ℕ, Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖x‖ ^ n *
        ‖pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex f) x‖ ^ 2)
      volume := by
  obtain ⟨A, hA, hbase⟩ :=
    pekar_real_minimizer_exponential_bound f hmass henergy hpos ha haμ
  exact ⟨pekar_all_derivative_exponential_bound_of_base
    (SobolevRealWeakSpace.toComplex f) hmass henergy ha haμ hA.le hbase,
    integrable_pekar_real_minimizer_polynomial_moment f hmass henergy hpos⟩

end Spatial.Analysis
