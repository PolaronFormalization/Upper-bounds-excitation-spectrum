import ExcitationUpperBound.Pekar.Electron.ReducedInverseWeakForm
import ExcitationUpperBound.Trial.Residual.ResidualElectronForm
import ExcitationUpperBound.Trial.Electron.ElectronTranslationDerivatives

/-! The genuine vector-valued centered electron form and its exact
reduced-inverse equation. Coefficient identities are proved on the
original Bochner weak H¹ graph, including every test vector. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ContDiff
namespace Spatial.Analysis
variable {I H : Type*} [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "EH" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)

theorem residualElectronGraphCoordinates_coordinate (b : HilbertBasis I ℂ H)
    (G : ResidualElectronSobolevSpace H) (i : I) (β : SobolevMultiIndex 1) :
    (residualElectronGraphCoordinates b G i).val β =
      (electronCoefficientUnitary b).symm (G.val β) i := by
  have h := congrArg (fun F : EH => (electronCoefficientUnitary b).symm F i)
    (residualElectronGraphCoordinates_component b G β)
  change (electronCoefficientUnitary b).symm
    (electronCoefficientUnitary b (pekarResidualSobolevCoordinates
      (residualElectronGraphCoordinates b G) β)) i = _ at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

theorem residualElectronGraphCoordinates_amplification (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (F : EH) :
    residualElectronGraphCoordinates b (electronSobolevAmplification b T F) =
      electronSobolevCoefficientLift b T F := by
  apply lp.ext
  funext i
  apply sobolevWeakSpace_zeroth_injective 1
  change (residualElectronGraphCoordinates b (electronSobolevAmplification b T F) i).val
      (SobolevMultiIndex.zero 1) =
    (electronSobolevCoefficientLift b T F i).val (SobolevMultiIndex.zero 1)
  rw [residualElectronGraphCoordinates_coordinate]
  exact electronOperatorAmplification_coordinates b
    ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T) F i

theorem electronCoefficient_inner_hasSum (b : HilbertBasis I ℂ H) (F G : EH) :
    HasSum (fun i => ⟪(electronCoefficientUnitary b).symm F i,
      (electronCoefficientUnitary b).symm G i⟫_ℂ) ⟪F,G⟫_ℂ := by
  simpa only [LinearIsometryEquiv.inner_map_map] using
    lp.hasSum_inner (𝕜 := ℂ) ((electronCoefficientUnitary b).symm F)
      ((electronCoefficientUnitary b).symm G)

/-- The literal centered electron gradient, mass and potential pairings
on the actual vector Sobolev graph. -/
def pekarElectronVectorSesq (b : HilbertBasis I ℂ H) (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (henergy : pekarElectronEnergy u=pekarMassEnergy 1)
    (G K : ResidualElectronSobolevSpace H) : ℂ :=
  (∑ j : Fin 3, ⟪G.val (sobolevFirstIndex j),K.val (sobolevFirstIndex j)⟫_ℂ) -
    (3*pekarMassEnergy 1 : ℝ)*⟪G.val (SobolevMultiIndex.zero 1),K.val (SobolevMultiIndex.zero 1)⟫_ℂ -
    ⟪electronOperatorAmplification b (pekarPotentialCLM u hmass henergy)
      (G.val (SobolevMultiIndex.zero 1)),K.val (SobolevMultiIndex.zero 1)⟫_ℂ

theorem pekarElectronVectorSesq_hasSum (b : HilbertBasis I ℂ H) (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (henergy : pekarElectronEnergy u=pekarMassEnergy 1)
    (G K : ResidualElectronSobolevSpace H) :
    HasSum (fun i => pekarElectronSesq u hmass henergy
      (residualElectronGraphCoordinates b G i) (residualElectronGraphCoordinates b K i))
      (pekarElectronVectorSesq b u hmass henergy G K) := by
  have hcoord (β : SobolevMultiIndex 1) :
      HasSum (fun i => ⟪(residualElectronGraphCoordinates b G i).val β,
        (residualElectronGraphCoordinates b K i).val β⟫_ℂ) ⟪G.val β,K.val β⟫_ℂ := by
    simpa only [residualElectronGraphCoordinates_coordinate] using
      electronCoefficient_inner_hasSum b (G.val β) (K.val β)
  have hgrad := hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
    hcoord (sobolevFirstIndex j))
  have hpot : HasSum (fun i =>
      ⟪pekarPotentialCLM u hmass henergy ((residualElectronGraphCoordinates b G i).val (SobolevMultiIndex.zero 1)),
        (residualElectronGraphCoordinates b K i).val (SobolevMultiIndex.zero 1)⟫_ℂ)
      ⟪electronOperatorAmplification b (pekarPotentialCLM u hmass henergy)
        (G.val (SobolevMultiIndex.zero 1)),K.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
    simpa only [residualElectronGraphCoordinates_coordinate,electronOperatorAmplification_coordinates] using
      electronCoefficient_inner_hasSum b
        (electronOperatorAmplification b (pekarPotentialCLM u hmass henergy) (G.val (SobolevMultiIndex.zero 1)))
        (K.val (SobolevMultiIndex.zero 1))
  simpa only [pekarElectronSesq,PiLp.inner_apply,sobolevGradientCLM_apply,pekarElectronVectorSesq] using
    (hgrad.sub ((hcoord (SobolevMultiIndex.zero 1)).mul_left
      ((3*pekarMassEnergy 1 : ℝ) : ℂ))).sub hpot

theorem pekarElectronVectorSesq_re_self (b : HilbertBasis I ℂ H) (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (henergy : pekarElectronEnergy u=pekarMassEnergy 1) (G : ResidualElectronSobolevSpace H) :
    (pekarElectronVectorSesq b u hmass henergy G G).re = pekarPhysicalElectronForm b u G := by
  have h := (pekarElectronVectorSesq_hasSum b u hmass henergy G G).mapL Complex.reCLM
  simp only [Complex.reCLM_apply,pekarElectronSesq_re_self] at h
  rw [pekarPhysicalElectronForm_eq_coordinates]
  exact h.unique (pekarResidualElectronForm_hasSum u (residualElectronGraphCoordinates b G))

variable (u : SobolevWeakSpace 1)
  (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
  (henergy : pekarElectronEnergy u=pekarMassEnergy 1)
  (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
  (hpositive : ∀ x, 0 < ρ x)
  (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x => (ρ x : ℂ))
local notation "R" => pekarReducedInverseH1 u hmass henergy ρ hρ hpositive hu
local notation "S" => pekarReducedInverseSquareRoot u hmass henergy ρ hρ hpositive hu

/-- The physical weak equation against arbitrary original vector H¹ tests. -/
theorem pekarReducedElectronVector_weak_form (b : HilbertBasis I ℂ H)
    (F : EH) (G : ResidualElectronSobolevSpace H) :
    pekarElectronVectorSesq b u hmass henergy G (electronSobolevAmplification b R F) =
      ⟪G.val (SobolevMultiIndex.zero 1),
        electronOperatorAmplification b (pekarElectronExcitationProjection u) F⟫_ℂ := by
  have h := pekarElectronVectorSesq_hasSum b u hmass henergy G (electronSobolevAmplification b R F)
  rw [residualElectronGraphCoordinates_amplification] at h
  change HasSum (fun i => pekarElectronSesq u hmass henergy
    (residualElectronGraphCoordinates b G i) (R ((electronCoefficientUnitary b).symm F i))) _ at h
  simp only [pekarReducedInverseH1_weak_form] at h
  have hk := electronCoefficient_inner_hasSum b (G.val (SobolevMultiIndex.zero 1))
    (electronOperatorAmplification b (pekarElectronExcitationProjection u) F)
  simp only [electronOperatorAmplification_coordinates,← residualElectronGraphCoordinates_coordinate] at hk
  exact h.unique hk

/-- The unlocalized correction's actual electron energy is precisely the
square-root reduced-inverse norm. -/
theorem pekarReducedElectronVector_energy (b : HilbertBasis I ℂ H) (F : EH) :
    pekarPhysicalElectronForm b u (electronSobolevAmplification b R F) =
      ‖electronOperatorAmplification b S F‖^2 := by
  rw [pekarPhysicalElectronForm_eq_coordinates,residualElectronGraphCoordinates_amplification,
    electronOperatorAmplification_apply,LinearIsometryEquiv.norm_map]
  have h := pekarResidualElectronForm_hasSum u (electronSobolevCoefficientLift b R F)
  change HasSum (fun i => pekarElectronForm u (R ((electronCoefficientUnitary b).symm F i))) _ at h
  simp only [pekarReducedInverseH1_energy] at h
  exact h.unique (hilbertSumMap_norm_sq_hasSum S ((electronCoefficientUnitary b).symm F))

end Spatial.Analysis
