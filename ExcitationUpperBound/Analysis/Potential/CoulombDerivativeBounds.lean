import ExcitationUpperBound.Analysis.Potential.CoulombDerivativeFormula
import ExcitationUpperBound.Analysis.Potential.CoulombFourierMomentBound

/-! Uniform bounds and decay of the classical derivatives of the actual
Coulomb potential. No square-integrability of that potential is required. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private lemma integrable_coulombDerivativeSymbol {m : ℕ} (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume)
    (β : SobolevMultiIndex m) :
    Integrable (fun k => sobolevFourierMonomial β k *
      ((4 * Real.pi : ℝ) • (((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral
        (g.val (SobolevMultiIndex.zero m)) k))) volume := by
  have hi := (integrable_coulombFourier_monomial g h1 β).const_mul
    (((4 * Real.pi : ℝ) : ℂ))
  apply hi.congr
  exact Eventually.of_forall (fun k => by
    change (((4 * Real.pi : ℝ) : ℂ)) * (sobolevFourierMonomial β k *
      (((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral
        (g.val (SobolevMultiIndex.zero m)) k)) = _
    simp only [Complex.real_smul]
    ring)

/-- Each admitted classical Coulomb derivative is continuous and vanishes
at infinity, on the original spatial representative. -/
theorem coulombPotential_derivative_continuous_vanishes {m : ℕ}
    (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (SobolevMultiIndex.zero m)) 3 volume)
    (β : SobolevMultiIndex m) :
    Continuous (coordinateWordDerivative β.word
      (coulombPotential (g.val (SobolevMultiIndex.zero m)))) ∧
    Tendsto (coordinateWordDerivative β.word
      (coulombPotential (g.val (SobolevMultiIndex.zero m))))
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  rw [coulombPotential_coordinateWordDerivative g h1 h3 β]
  exact physicalFourierInvIntegral_continuous_vanishes _
    (integrable_coulombDerivativeSymbol g h1 β)

/-- A single constant controls all admitted derivatives in the original
L¹ and weak Sobolev norms. -/
theorem exists_coulombPotential_derivative_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SobolevWeakSpace m),
      ∀ h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume,
      ∀ h3 : MemLp (g.val (SobolevMultiIndex.zero m)) 3 volume,
      ∀ (β : SobolevMultiIndex m) (x : Spatial.EuclideanSpace3),
      ‖coordinateWordDerivative β.word
        (coulombPotential (g.val (SobolevMultiIndex.zero m))) x‖ ≤
      C * ((∫ y, ‖g.val (SobolevMultiIndex.zero m) y‖) + ‖g‖) := by
  obtain ⟨B, hB, hb⟩ := exists_coulombFourier_moment_bound m
  let A := dilationAmplitude (2 * Real.pi)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨A * (4 * Real.pi) * B, by positivity, ?_⟩
  intro g h1 h3 β x
  let w : Spatial.EuclideanSpace3 → ℂ := fun k => ((‖k‖⁻¹) ^ 2 : ℝ) •
    physicalFourierIntegral (g.val (SobolevMultiIndex.zero m)) k
  let s : Spatial.EuclideanSpace3 → ℂ := fun k =>
    sobolevFourierMonomial β k * ((4 * Real.pi : ℝ) • w k)
  have hs : Integrable s volume := integrable_coulombDerivativeSymbol g h1 β
  have hm : Integrable (fun k => ‖k‖ ^ β.degree * ‖w k‖) volume :=
    integrable_coulombFourier_norm_moment β.property g h1
  have hsymbol : (∫ k : Spatial.EuclideanSpace3, ‖s k‖) ≤
      (4 * Real.pi) * ∫ k : Spatial.EuclideanSpace3, ‖k‖ ^ β.degree * ‖w k‖ := by
    rw [← integral_const_mul]
    apply integral_mono hs.norm (hm.const_mul (4 * Real.pi))
    intro k
    change ‖sobolevFourierMonomial β k * ((4 * Real.pi : ℝ) • w k)‖ ≤
      (4 * Real.pi) * (‖k‖ ^ β.degree * ‖w k‖)
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
    have hmono : ‖sobolevFourierMonomial β k‖ ≤ ‖k‖ ^ β.degree := by
      rw [← fourierCoordinateWord_sobolev]
      simpa only [β.word_length] using norm_fourierCoordinateWord_le β.word k
    nlinarith [mul_le_mul_of_nonneg_right hmono
      (mul_nonneg (by positivity : 0 ≤ 4 * Real.pi) (norm_nonneg (w k)))]
  have hbound := hb β.degree β.property g h1
  change (∫ k : Spatial.EuclideanSpace3, ‖k‖ ^ β.degree * ‖w k‖) ≤
    B * ((∫ y, ‖g.val (SobolevMultiIndex.zero m) y‖) + ‖g‖) at hbound
  rw [coulombPotential_coordinateWordDerivative g h1 h3 β]
  have hnorm : ‖physicalFourierInvIntegral s x‖ ≤ A * ∫ k, ‖s k‖ :=
    physicalFourierInvIntegral_norm_bound s hs x
  change ‖physicalFourierInvIntegral s x‖ ≤
    (A * (4 * Real.pi) * B) * ((∫ y, ‖g.val (SobolevMultiIndex.zero m) y‖) + ‖g‖)
  calc
    _ ≤ A * (∫ k : Spatial.EuclideanSpace3, ‖s k‖) := hnorm
    _ ≤ A * ((4 * Real.pi) *
        ∫ k : Spatial.EuclideanSpace3, ‖k‖ ^ β.degree * ‖w k‖) :=
      mul_le_mul_of_nonneg_left hsymbol hA
    _ = (A * (4 * Real.pi)) *
        (∫ k : Spatial.EuclideanSpace3, ‖k‖ ^ β.degree * ‖w k‖) := by ring
    _ ≤ (A * (4 * Real.pi)) *
        (B * ((∫ y, ‖g.val (SobolevMultiIndex.zero m) y‖) + ‖g‖)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hA (by positivity))
    _ = _ := by ring

/-- At the blueprint's H^(r+2) regularity, L³ is derived rather than assumed. -/
theorem exists_coulombPotential_highSobolev_derivative_bound (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SobolevWeakSpace (r + 2)),
      ∀ h1 : Integrable (g.val (SobolevMultiIndex.zero (r + 2))) volume,
      ∀ (β : SobolevMultiIndex (r + 2)) (x : Spatial.EuclideanSpace3),
      ‖coordinateWordDerivative β.word
        (coulombPotential (g.val (SobolevMultiIndex.zero (r + 2)))) x‖ ≤
      C * ((∫ y, ‖g.val (SobolevMultiIndex.zero (r + 2)) y‖) + ‖g‖) := by
  obtain ⟨C, hC, hc⟩ := exists_coulombPotential_derivative_bound (r + 2)
  exact ⟨C, hC, fun g h1 β x => hc g h1 (sobolevHighOrder_memLp_three g) β x⟩

end Spatial.Analysis
