import ExcitationUpperBound.Pekar.Field.FieldCorrectionBounds
import ExcitationUpperBound.Analysis.FieldSandwichParts

/-! Uniform H¹ estimates for the two actual reduced-inverse correction parts. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
set_option maxHeartbeats 1000000

variable (u : SobolevWeakSpace 1)
  (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖^2 = 1)
  (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
  (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hpositive : ∀ x, 0 < ρ x)
  (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x => (ρ x : ℂ))
local notation "Rhalf" => pekarReducedInverseSquareRoot u hmass henergy ρ hρ hpositive hu
local notation "Thalf" => pekarReducedInverseSquareRootH1 u hmass henergy ρ hρ hpositive hu
local notation "TR" => pekarReducedInverseH1 u hmass henergy ρ hρ hpositive hu
variable {I : Type*}
private theorem halfExponent_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) halfExponent_nonneg
local notation "FG" => Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector (1/2) halfExponent_nonneg
variable (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)

private theorem localizedPekarFieldPart_sobolev_norm
    (r : ℝ) (hr : 0 ≤ r) (c : ℝ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (F : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace)
    (hF : ‖(electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint).comp
      (F.comp (electronNumberGraphAmplification b
        (electronSobolevValueOperator (sobolevRankOneProjector u))))‖ ≤
      fieldSandwichUniformConstant Thalf (sobolevRankOneProjector u) r c A)
    (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R) (Γ : FG) :
    ‖electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp TR)
      (F (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
        (u.val (SobolevMultiIndex.zero 1)) Γ))‖ ≤
      pekarFieldCorrectionSobolevConstant u hmass henergy ρ hρ hpositive hu r c A * ‖Γ‖ := by
  let B := sobolevCutoffOperator 1 R hR
  let S := sobolevRankOneProjector u
  let v := weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
    (u.val (SobolevMultiIndex.zero 1)) Γ
  let K := (electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint).comp
    (F.comp (electronNumberGraphAmplification b (electronSobolevValueOperator S)))
  have hcomp : (electronSobolevAmplification b (B.comp Thalf)).comp
      (electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint) =
      electronSobolevAmplification b (B.comp TR) := by
    rw [pekarReducedInverseSquareRootH1_value_adjoint, electronSobolevAmplification_comp,
      ContinuousLinearMap.comp_assoc, pekarReducedInverseSquareRootH1_comp_squareRoot]
  have hpoint : electronSobolevAmplification b (B.comp Thalf) (K v) =
      electronSobolevAmplification b (B.comp TR) (F v) := by
    change electronSobolevAmplification b (B.comp Thalf)
      (electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint
        (F (electronNumberGraphAmplification b (electronSobolevValueOperator S) v))) = _
    rw [show electronNumberGraphAmplification b (electronSobolevValueOperator S) v = v from
      electronNumberGraphAmplification_groundTensor b u hmass Γ]
    exact DFunLike.congr_fun hcomp (F v)
  have hv : ‖v‖ = ‖Γ‖ := by
    dsimp [v]
    rw [weightedSimpleTensor_norm]
    have hn : ‖u.val (SobolevMultiIndex.zero 1)‖ = 1 := by
      nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
    rw [hn, one_mul]
  have hout : ‖electronSobolevAmplification b (B.comp Thalf)‖ ≤
      (Fintype.card (SobolevMultiIndex 1) : ℝ) * sobolevCutoffUniformConstant 1 * ‖Thalf‖ := by
    refine (electronSobolevAmplification_norm_le b _).trans ?_
    calc
      _ ≤ (Fintype.card (SobolevMultiIndex 1) : ℝ) * (‖B‖ * ‖Thalf‖) :=
        mul_le_mul_of_nonneg_left (B.opNorm_comp_le Thalf) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact sobolevCutoffOperator_uniform_norm 1 R hR hlarge
  have hin : ‖K v‖ ≤ fieldSandwichUniformConstant Thalf S r c A * ‖Γ‖ :=
    (K.le_opNorm v).trans (by rw [hv]; exact mul_le_mul_of_nonneg_right hF (norm_nonneg Γ))
  change ‖electronSobolevAmplification b (B.comp TR) (F v)‖ ≤ _
  rw [← hpoint]
  have hnonneg : 0 ≤ (Fintype.card (SobolevMultiIndex 1) : ℝ) *
      sobolevCutoffUniformConstant 1 * ‖Thalf‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sobolevCutoffUniformConstant_nonneg 1))
      (norm_nonneg Thalf)
  exact ((electronSobolevAmplification b (B.comp Thalf)).le_opNorm _).trans
    ((mul_le_mul hout hin (norm_nonneg _) hnonneg).trans (le_of_eq (by
      unfold pekarFieldCorrectionSobolevConstant; dsimp [S]; ring)))

variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
  (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)

/-- The actual annihilation correction has a cutoff-independent H¹ bound. -/
theorem localizedPekarAnnihilationCorrection_sobolev_norm
    (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) (Γ : FG) :
    ‖electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp TR)
      (transformedTranslatedAnnihilation m hm hr hb hp A y
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
        (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
          (u.val (SobolevMultiIndex.zero 1)) Γ))‖ ≤
      pekarFieldCorrectionSobolevConstant u hmass henergy ρ hρ hpositive hu r c A * ‖Γ‖ :=
  localizedPekarFieldPart_sobolev_norm u hmass henergy ρ hρ hpositive hu b r hr c A _
    (transformedSmoothedAnnihilation_cutoff_norm m hm hr hb hp A y b Thalf
      (sobolevRankOneProjector u) c ℓ hℓ) R hR hlarge Γ

/-- The actual creation correction has a cutoff-independent H¹ bound. -/
theorem localizedPekarCreationCorrection_sobolev_norm
    (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) (Γ : FG) :
    ‖electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp TR)
      (transformedTranslatedCreation m hm hr hb hp A y
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
        (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
          (u.val (SobolevMultiIndex.zero 1)) Γ))‖ ≤
      pekarFieldCorrectionSobolevConstant u hmass henergy ρ hρ hpositive hu r c A * ‖Γ‖ :=
  localizedPekarFieldPart_sobolev_norm u hmass henergy ρ hρ hpositive hu b r hr c A _
    (transformedSmoothedCreation_cutoff_norm m hm hr hb hp A y b Thalf
      (sobolevRankOneProjector u) c ℓ hℓ) R hR hlarge Γ

end Spatial.Analysis
