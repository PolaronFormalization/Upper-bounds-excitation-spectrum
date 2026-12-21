import ExcitationUpperBound.Trial.Electron.ElectronSobolevAmplificationComposition

/-! Uniform H¹ bounds for the actual reduced-inverse field correction.
The two square-root factors of the original Pekar inverse absorb the
singular field through the proved strong sandwich. -/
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

theorem pekarReducedInverseSquareRootH1_comp_squareRoot :
    (Thalf).comp Rhalf = TR := by
  apply ContinuousLinearMap.ext
  intro f
  apply sobolevWeakSpace_zeroth_injective 1
  change (Thalf (Rhalf f)).val (SobolevMultiIndex.zero 1) =
    (TR f).val (SobolevMultiIndex.zero 1)
  rw [pekarReducedInverseSquareRootH1_zeroth_apply]
  exact DFunLike.congr_fun
    (pekarReducedInverseSquareRoot_comp_self u hmass henergy ρ hρ hpositive hu) f

theorem pekarReducedInverseSquareRootH1_value_adjoint :
    (electronSobolevValueOperator Thalf).adjoint = Rhalf := by
  rw [show electronSobolevValueOperator Thalf = Rhalf from
    pekarReducedInverseSquareRootH1_zeroth u hmass henergy ρ hρ hpositive hu]
  exact (pekarReducedInverseSquareRoot_isPositive u hmass henergy ρ hρ hpositive hu).isSymmetric.clm_adjoint_eq

variable {I : Type*}
private theorem halfExponent_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) halfExponent_nonneg
local notation "FG" => Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector (1/2) halfExponent_nonneg

variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
variable (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
  (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
  (S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)

/-- Any genuine bounded H¹ localization may follow the reduced inverse.
The identity retains the original field, electron operator and number graph. -/
theorem pekarReducedFieldSobolev_factorization
    (B : SobolevWeakSpace 1 →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) (v : NG) :
    electronSobolevAmplification b (B.comp TR)
      ((transformedTranslatedAnnihilation m hm hr hb hp A y g +
          transformedTranslatedCreation m hm hr hb hp A y g)
        (electronNumberGraphAmplification b (electronSobolevValueOperator S) v)) =
      electronSobolevAmplification b (B.comp Thalf)
        (transformedSmoothedField m hm hr hb hp A y b Thalf S g v) := by
  have hcomp : (electronSobolevAmplification b (B.comp Thalf)).comp
      (electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint) =
      electronSobolevAmplification b (B.comp TR) := by
    rw [pekarReducedInverseSquareRootH1_value_adjoint,
      electronSobolevAmplification_comp, ContinuousLinearMap.comp_assoc,
      pekarReducedInverseSquareRootH1_comp_squareRoot]
  let v' := electronNumberGraphAmplification b (electronSobolevValueOperator S) v
  let a := transformedTranslatedAnnihilation m hm hr hb hp A y g v'
  let d := transformedTranslatedCreation m hm hr hb hp A y g v'
  have hpoint (w : Spatial.Bosons.ElectronPhononSpace) :
      electronSobolevAmplification b (B.comp Thalf)
        (electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint w) =
      electronSobolevAmplification b (B.comp TR) w := DFunLike.congr_fun hcomp w
  change electronSobolevAmplification b (B.comp TR) (a+d) =
    electronSobolevAmplification b (B.comp Thalf)
      (electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint a +
        electronOperatorAmplification b (electronSobolevValueOperator Thalf).adjoint d)
  rw [map_add, map_add, hpoint a, hpoint d]

theorem pekarReducedCutoffFieldSobolev_norm
    (B : SobolevWeakSpace 1 →L[ℂ] SobolevWeakSpace 1)
    (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) (v : NG) :
    ‖electronSobolevAmplification b (B.comp TR)
      ((transformedTranslatedAnnihilation m hm hr hb hp A y
          (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) +
        transformedTranslatedCreation m hm hr hb hp A y
          (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property))
        (electronNumberGraphAmplification b (electronSobolevValueOperator S) v))‖ ≤
      (Fintype.card (SobolevMultiIndex 1) : ℝ) * ‖B‖ * ‖Thalf‖ *
        fieldSandwichUniformConstant Thalf S r c A * ‖v‖ := by
  rw [pekarReducedFieldSobolev_factorization]
  have hout : ‖electronSobolevAmplification b (B.comp Thalf)‖ ≤
      (Fintype.card (SobolevMultiIndex 1) : ℝ) * ‖B‖ * ‖Thalf‖ :=
    (electronSobolevAmplification_norm_le b (B.comp Thalf)).trans
      ((mul_le_mul_of_nonneg_left (B.opNorm_comp_le Thalf) (Nat.cast_nonneg _)).trans
        (le_of_eq (by ring)))
  have hin : ‖transformedSmoothedField m hm hr hb hp A y b Thalf S
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) v‖ ≤
      fieldSandwichUniformConstant Thalf S r c A * ‖v‖ :=
    ((cutoffFieldSandwich m hm hr hb hp A y b Thalf S c ℓ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right
        (cutoffFieldSandwich_uniform_norm m hm hr hb hp A y b Thalf S c ℓ hℓ) (norm_nonneg v))
  exact ((electronSobolevAmplification b (B.comp Thalf)).le_opNorm _).trans
    ((mul_le_mul hout hin (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))

/-- The constant for the actual compactly supported correction is independent
of the spatial radius, momentum cutoff and electron translation. -/
def pekarFieldCorrectionSobolevConstant (r c : ℝ) (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) : ℝ :=
  (Fintype.card (SobolevMultiIndex 1) : ℝ) * sobolevCutoffUniformConstant 1 * ‖Thalf‖ *
    fieldSandwichUniformConstant Thalf (sobolevRankOneProjector u) r c A

include hr in
theorem pekarFieldCorrectionSobolevConstant_nonneg (c : ℝ) :
    0 ≤ pekarFieldCorrectionSobolevConstant u hmass henergy ρ hρ hpositive hu r c A := by
  unfold pekarFieldCorrectionSobolevConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sobolevCutoffUniformConstant_nonneg 1)) (norm_nonneg Thalf))
      (fieldSandwichUniformConstant_nonneg hr A Thalf (sobolevRankOneProjector u) c)

/-- The blueprint's actual vector `u_R R Φ(Ah_L,x+y)(ψ⊗Γ)` lies in the
original vector H¹ graph and has a norm bounded uniformly in `L` and `R≥1`.
The right side uses only the original Fock number-half graph norm. -/
theorem localizedPekarFieldCorrection_sobolev_norm
    (R : ℝ) (hR : 0 < R) (hlarge : 1 ≤ R)
    (c : ℝ) (ℓ : PositiveCutoff) (hℓ : 1 ≤ ℓ.val) (Γ : FG) :
    ‖electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp TR)
      ((transformedTranslatedAnnihilation m hm hr hb hp A y
          (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) +
        transformedTranslatedCreation m hm hr hb hp A y
          (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property))
        (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
          (u.val (SobolevMultiIndex.zero 1)) Γ))‖ ≤
      pekarFieldCorrectionSobolevConstant u hmass henergy ρ hρ hpositive hu r c A * ‖Γ‖ := by
  have hbnd := pekarReducedCutoffFieldSobolev_norm u hmass henergy ρ hρ hpositive hu
    m hm hr hb hp A y b (sobolevRankOneProjector u) (sobolevCutoffOperator 1 R hR) c ℓ hℓ
      (weightedSimpleTensor volume Spatial.Bosons.Sector (1/2) halfExponent_nonneg
        (u.val (SobolevMultiIndex.zero 1)) Γ)
  rw [electronNumberGraphAmplification_groundTensor b u hmass,
    weightedSimpleTensor_norm] at hbnd
  have hn : ‖u.val (SobolevMultiIndex.zero 1)‖ = 1 := by
    nlinarith [norm_nonneg (u.val (SobolevMultiIndex.zero 1))]
  rw [hn, one_mul] at hbnd
  refine hbnd.trans ?_
  unfold pekarFieldCorrectionSobolevConstant
  gcongr
  · exact fieldSandwichUniformConstant_nonneg hr A Thalf (sobolevRankOneProjector u) c
  · exact sobolevCutoffOperator_uniform_norm 1 R hR hlarge

end Spatial.Analysis
