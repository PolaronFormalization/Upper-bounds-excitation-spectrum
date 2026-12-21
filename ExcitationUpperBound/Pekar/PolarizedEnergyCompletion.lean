import ExcitationUpperBound.Pekar.MomentumFullSpaceCompletion
import ExcitationUpperBound.Fock.NumberWeightedElectronSobolevDomain
import ExcitationUpperBound.Pekar.Electron.ReducedElectronVectorForm
import ExcitationUpperBound.Variational.HermitianEnergyDetermination

/-!
# Polarized centered energy on the original number-weighted electron graph

The diagonal physical Weyl completion determines the full sesquilinear
identity. All terms remain pairings of the original singular operators.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

namespace Spatial.Analysis

open MeasureTheory Bosons Operators SpatialInteraction.GrossTransform
open scoped InnerProductSpace

variable {I : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "zeroIndex" => SobolevMultiIndex.zero 1
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "singularForm" => weightedFullAlphaSingularHermitianForm
  unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "singularAnnihilation" => weightedFullAlphaSingularAnnihilationForm
  unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation

private def pairingPullback {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (L R : E →ₗ[ℂ] V) : Spatial.Operators.AlgebraicForm E :=
  ((innerₛₗ ℂ).comp L).compl₂ R

private theorem pairingPullback_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (L R : E →ₗ[ℂ] V) (u v : E) :
    pairingPullback L R u v = ⟪L u,R v⟫_ℂ := rfl

def numberWeightedElectronWeylInputLinear (g : Spatial.Bosons.OneBoson) :
    WeightedSobolev →ₗ[ℂ] freeFormOperator.domain where
  toFun G := show freeFormOperator.domain from
    constantWeylFormInput g (numberWeightedElectronSobolevFormInput G)
  map_add' G K := by
    apply Subtype.ext
    change fiberWeylUnitary (fun _ => g) stronglyMeasurable_const
      (numberWeightedElectronSobolevComponent zeroIndex (G+K)) = _
    simp only [map_add]
    rfl
  map_smul' c G := by
    apply Subtype.ext
    change fiberWeylUnitary (fun _ => g) stronglyMeasurable_const
      (numberWeightedElectronSobolevComponent zeroIndex (c • G)) = _
    simp only [map_smul]
    rfl

private def weightedSobolevNumberHalf : WeightedSobolev →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  (numberHalfMap.compLpL 2 volume).comp (residualElectronComponentCLM zeroIndex)

private def weightedSobolevAnnihilation (g : Spatial.Bosons.OneBoson) :
    WeightedSobolev →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  ((ordinaryAnnihilationHalfMap g).compLpL 2 volume).comp (residualElectronComponentCLM zeroIndex)

private def weightedSobolevAlphaGraph (α : ℝ) (hα : 1 ≤ α) :
    WeightedSobolev →L[ℂ] AlphaFullFormDomain α :=
  (alphaFullFormGraphMap α (by linarith)).comp numberWeightedElectronSobolevFormMap

/-- The original singular interaction plus the constant coherent field. -/
def pekarShiftedFullSpacePairing (α : ℝ) (hα : 1 ≤ α) (φ : Spatial.Bosons.OneBoson)
    (G K : WeightedSobolev) : ℂ :=
  singularForm α hα (-cv) (weightedSobolevAlphaGraph α hα G) (weightedSobolevAlphaGraph α hα K) +
    (((α⁻¹^2 : ℝ):ℂ)) *
      (⟪numberWeightedElectronSobolevComponent zeroIndex G,
          weightedSobolevAnnihilation ((α:ℂ) • φ) K⟫_ℂ +
        ⟪weightedSobolevAnnihilation ((α:ℂ) • φ) G,
          numberWeightedElectronSobolevComponent zeroIndex K⟫_ℂ)

theorem pekarShiftedFullSpacePairing_re_self (α : ℝ) (hα : 1 ≤ α) (φ : Spatial.Bosons.OneBoson)
    (G : WeightedSobolev) :
    (pekarShiftedFullSpacePairing α hα φ G G).re =
      physicalShiftedInteraction α hα φ (numberWeightedElectronSobolevFormInput G) := by
  have hs : singularAnnihilation α hα (-cv)
      (weightedSobolevAlphaGraph α hα G) (weightedSobolevAlphaGraph α hα G) =
      -singularAnnihilation α hα cv
        (weightedSobolevAlphaGraph α hα G) (weightedSobolevAlphaGraph α hα G) := by
    have h := congrArg (fun B : BoundedForm (AlphaFullFormDomain α) =>
      B (weightedSobolevAlphaGraph α hα G) (weightedSobolevAlphaGraph α hα G))
      (weightedFullAlphaSingularAnnihilationForm_neg unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα cv)
    exact h
  rw [pekarShiftedFullSpacePairing,weightedFullAlphaSingularHermitianForm_apply_annihilation,hs]
  unfold physicalShiftedInteraction
  rw [numberWeightedElectronSobolevFormInput_numberFamily]
  have hi := inner_re_symm (𝕜 := ℂ)
    (weightedSobolevAnnihilation ((α:ℂ) • φ) G)
    (numberWeightedElectronSobolevComponent zeroIndex G)
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.star_def,Complex.conj_re,Complex.neg_re]
  change -_ - _ + α⁻¹^2*(_+_) = -2*_+2*α⁻¹^2*_
  change (⟪weightedSobolevAnnihilation ((α:ℂ) • φ) G,
    numberWeightedElectronSobolevComponent zeroIndex G⟫_ℂ).re = _ at hi
  rw [hi]
  let u := numberWeightedElectronSobolevFormInput G
  let s := singularAnnihilation α hα cv
    (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)
  let a := ⟪u.val,((ordinaryAnnihilationHalfMap ((α:ℂ) • φ)).compLpL 2 volume
    (G.val zeroIndex))⟫_ℂ
  change -s.re-s.re+α⁻¹^2*(a.re+a.re) = -2*s.re+2*α⁻¹^2*a.re
  ring

theorem pekarCenteredElectronVectorSesq_conj_symm (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (G K : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy G K =
    star (pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy K G) := by
  have h := (pekarElectronVectorSesq_hasSum bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy K G).star
  simp only [pekarElectronSesq_conj_symm] at h
  exact (pekarElectronVectorSesq_hasSum bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy G K).unique h

private def weightedSobolevElectronForm (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) :
    Spatial.Operators.AlgebraicForm WeightedSobolev :=
  (∑ j : Fin 3, pairingPullback
    (numberWeightedElectronSobolevComponent (sobolevFirstIndex j)).toLinearMap
    (numberWeightedElectronSobolevComponent (sobolevFirstIndex j)).toLinearMap) -
  (((3*pekarMassEnergy 1 : ℝ):ℂ)) • pairingPullback
    (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap
    (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap -
  pairingPullback
    ((electronOperatorAmplification bF (pekarPotentialCLM pekarCenteredMinimizer
      pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy)).toLinearMap.comp
        (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap)
    (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap

private theorem weightedSobolevElectronForm_apply (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (G K : WeightedSobolev) :
    weightedSobolevElectronForm bF G K =
      pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy (numberWeightedElectronSobolevAmbient G)
          (numberWeightedElectronSobolevAmbient K) := by
  simp only [weightedSobolevElectronForm,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,pairingPullback_apply,smul_eq_mul,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,numberWeightedElectronSobolevComponent_apply,pekarElectronVectorSesq]

private def weightedSobolevSingularForm (α : ℝ) (hα : 1 ≤ α) :
    Spatial.Operators.AlgebraicForm WeightedSobolev where
  toFun G := ((singularForm α hα (-cv) (weightedSobolevAlphaGraph α hα G)).comp
    (weightedSobolevAlphaGraph α hα)).toLinearMap
  map_add' G K := by
    ext V
    change singularForm α hα (-cv) (weightedSobolevAlphaGraph α hα (G+K))
      (weightedSobolevAlphaGraph α hα V) = _
    simp only [map_add,ContinuousLinearMap.add_apply]
    rfl
  map_smul' c G := by
    ext V
    change singularForm α hα (-cv) (weightedSobolevAlphaGraph α hα (c • G))
      (weightedSobolevAlphaGraph α hα V) = _
    simp only [map_smul,map_smulₛₗ,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rfl

private def weightedSobolevShiftedForm (α : ℝ) (hα : 1 ≤ α) (φ : Spatial.Bosons.OneBoson) :
    Spatial.Operators.AlgebraicForm WeightedSobolev :=
  weightedSobolevSingularForm α hα +
  (((α⁻¹^2 : ℝ):ℂ)) •
    (pairingPullback (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap
      (weightedSobolevAnnihilation ((α:ℂ) • φ)).toLinearMap +
    pairingPullback (weightedSobolevAnnihilation ((α:ℂ) • φ)).toLinearMap
      (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap)

private theorem weightedSobolevShiftedForm_apply (α : ℝ) (hα : 1 ≤ α) (φ : Spatial.Bosons.OneBoson)
    (G K : WeightedSobolev) :
    weightedSobolevShiftedForm α hα φ G K = pekarShiftedFullSpacePairing α hα φ G K := rfl

private theorem pekarShiftedFullSpacePairing_hermitian (α : ℝ) (hα : 1 ≤ α) (φ : Spatial.Bosons.OneBoson)
    (G K : WeightedSobolev) :
    pekarShiftedFullSpacePairing α hα φ G K = star (pekarShiftedFullSpacePairing α hα φ K G) := by
  rw [pekarShiftedFullSpacePairing,pekarShiftedFullSpacePairing,
    weightedFullAlphaSingularHermitianForm_hermitian]
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,inner_conj_symm]
  ring

/-- Polarized identity for the actual original Hamiltonian with the
physical momentum-dependent Pekar displacement. -/
theorem fullSpacePhysicalForm_momentum_pekar_pairing
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (G K : WeightedSobolev) :
    fullSpacePhysicalForm α hα
      (numberWeightedElectronWeylInputLinear (pekarCoherentDisplacement α P) G)
      (numberWeightedElectronWeylInputLinear (pekarCoherentDisplacement α P) K) -
      ((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass) : ℝ):ℂ) *
        ⟪numberWeightedElectronSobolevComponent zeroIndex G,
          numberWeightedElectronSobolevComponent zeroIndex K⟫_ℂ =
    pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy (numberWeightedElectronSobolevAmbient G)
        (numberWeightedElectronSobolevAmbient K) +
      (((α⁻¹^2 : ℝ):ℂ))*⟪weightedSobolevNumberHalf G,weightedSobolevNumberHalf K⟫_ℂ +
      pekarShiftedFullSpacePairing α hα (momentumDressedPekarField α P) G K := by
  let W := numberWeightedElectronWeylInputLinear (pekarCoherentDisplacement α P)
  let A := (numberWeightedElectronSobolevComponent zeroIndex).toLinearMap
  let N := weightedSobolevNumberHalf.toLinearMap
  let e : ℝ := pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass)
  let L : Spatial.Operators.AlgebraicForm WeightedSobolev :=
    ((fullSpacePhysicalForm α hα).comp W).compl₂ W - (e:ℂ) • pairingPullback A A
  let R : Spatial.Operators.AlgebraicForm WeightedSobolev :=
    weightedSobolevElectronForm bF + (((α⁻¹^2 : ℝ):ℂ)) • pairingPullback N N +
      weightedSobolevShiftedForm α hα (momentumDressedPekarField α P)
  have hL : ∀ U V, L U V = star (L V U) := by
    intro U V
    change fullSpacePhysicalForm α hα (W U) (W V)-(e:ℂ)*⟪A U,A V⟫_ℂ =
      star (fullSpacePhysicalForm α hα (W V) (W U)-(e:ℂ)*⟪A V,A U⟫_ℂ)
    rw [fullSpacePhysicalForm_hermitian]
    simp only [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,inner_conj_symm]
    ring
  have hR : ∀ U V, R U V = star (R V U) := by
    intro U V
    change weightedSobolevElectronForm bF U V+ (((α⁻¹^2 : ℝ):ℂ))*⟪N U,N V⟫_ℂ+
      weightedSobolevShiftedForm α hα (momentumDressedPekarField α P) U V = _
    simp only [R,LinearMap.add_apply,LinearMap.smul_apply,pairingPullback_apply,
      weightedSobolevElectronForm_apply,weightedSobolevShiftedForm_apply,smul_eq_mul]
    rw [pekarCenteredElectronVectorSesq_conj_symm,pekarShiftedFullSpacePairing_hermitian]
    simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,inner_conj_symm]
    ring
  have hd : ∀ U, SpatialVariational.energy L U = SpatialVariational.energy R U := by
    intro U
    have h := fullSpacePhysicalForm_momentum_pekar_completion bF α hα P
      (numberWeightedElectronSobolevFormInput U) (numberWeightedElectronSobolevAmbient U)
      rfl (numberWeightedElectronSobolevFormInput_gradient U)
    change (L U U).re = (R U U).re
    simp only [L,R,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.compl₂_apply,pairingPullback_apply,smul_eq_mul,
      weightedSobolevElectronForm_apply,weightedSobolevShiftedForm_apply,
      Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow,
      Complex.ofReal_re,pekarElectronVectorSesq_re_self,pekarShiftedFullSpacePairing_re_self]
    rw [numberWeightedElectronSobolevFormInput_numberHalf] at h
    convert! h using 1 <;> norm_cast
  have he := hermitianForm_eq_of_energy_eq L R hL hR hd
  have hh := congrArg (fun q : Spatial.Operators.AlgebraicForm WeightedSobolev => q G K) he
  simpa only [L,R,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.compl₂_apply,pairingPullback_apply,smul_eq_mul,
    weightedSobolevElectronForm_apply,weightedSobolevShiftedForm_apply,W,A,N,e,
    ContinuousLinearMap.coe_coe] using hh


private def weightedSobolevOriginalInputLinear : WeightedSobolev →ₗ[ℂ] freeFormOperator.domain where
  toFun G := show freeFormOperator.domain from numberWeightedElectronSobolevFormInput G
  map_add' G K := by
    apply Subtype.ext
    exact congrArg Subtype.val (numberWeightedElectronSobolevFormLinear.map_add G K)
  map_smul' c G := by
    apply Subtype.ext
    exact congrArg Subtype.val (numberWeightedElectronSobolevFormLinear.map_smul c G)

/-- Exact original kinetic, number, and singular interaction pairings on
arbitrary actual number-weighted weak electron H¹ sections. -/
theorem fullSpacePhysicalForm_numberWeightedSobolev_pairing
    (α : ℝ) (hα : 1 ≤ α) (G K : WeightedSobolev) :
    fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from numberWeightedElectronSobolevFormInput G)
      (show freeFormOperator.domain from numberWeightedElectronSobolevFormInput K) =
      (∑ j : Fin 3, ⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) G,
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j) K⟫_ℂ) +
      (((α⁻¹^2 : ℝ):ℂ))*⟪numberHalfMap.compLpL 2 volume (G.val zeroIndex),
        numberHalfMap.compLpL 2 volume (K.val zeroIndex)⟫_ℂ +
      singularForm α hα (-cv)
        (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput G))
        (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput K)) := by
  let U := weightedSobolevOriginalInputLinear
  let L : Spatial.Operators.AlgebraicForm WeightedSobolev := ((fullSpacePhysicalForm α hα).comp U).compl₂ U
  let R : Spatial.Operators.AlgebraicForm WeightedSobolev :=
    (∑ j : Fin 3, pairingPullback
      (numberWeightedElectronSobolevComponent (sobolevFirstIndex j)).toLinearMap
      (numberWeightedElectronSobolevComponent (sobolevFirstIndex j)).toLinearMap) +
    (((α⁻¹^2 : ℝ):ℂ)) • pairingPullback weightedSobolevNumberHalf.toLinearMap
      weightedSobolevNumberHalf.toLinearMap + weightedSobolevSingularForm α hα
  have hL : ∀ A B, L A B=star (L B A) := fun A B => fullSpacePhysicalForm_hermitian α hα _ _
  have hR : ∀ A B, R A B=star (R B A) := by
    intro A B
    change (∑ j : Fin 3, ⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A,
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j) B⟫_ℂ) +
      (((α⁻¹^2 : ℝ):ℂ))*⟪weightedSobolevNumberHalf A,weightedSobolevNumberHalf B⟫_ℂ+
      singularForm α hα (-cv) (weightedSobolevAlphaGraph α hα A) (weightedSobolevAlphaGraph α hα B) = _
    simp only [R,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,pairingPullback_apply,
      weightedSobolevSingularForm,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,
      smul_eq_mul,star_add,map_sum,star_mul,Complex.star_def,Complex.conj_ofReal,inner_conj_symm]
    rw [weightedFullAlphaSingularHermitianForm_hermitian]
    ring
    rfl
  have hd : ∀ A, SpatialVariational.energy L A=SpatialVariational.energy R A := by
    intro A
    let u := numberWeightedElectronSobolevFormInput A
    have h := fullSpacePhysicalForm_diagonal_kinetic α hα u
    have hg : ‖freeFormRadialMap u‖^2 =
        ∑ j : Fin 3, ‖numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A‖^2 := by
      rw [← numberWeightedElectronSobolevFormInput_gradient]
      exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    change (fullSpacePhysicalForm α hα (U A) (U A)).re = _
    change (fullSpacePhysicalForm α hα (U A) (U A)).re =
      ‖freeFormRadialMap u‖^2+α⁻¹^2*‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)‖^2-
        2*(singularAnnihilation α hα cv (weightedSobolevAlphaGraph α hα A)
          (weightedSobolevAlphaGraph α hα A)).re at h
    rw [hg,numberWeightedElectronSobolevFormInput_numberHalf] at h
    have hs : singularAnnihilation α hα (-cv)
        (weightedSobolevAlphaGraph α hα A) (weightedSobolevAlphaGraph α hα A) =
        -singularAnnihilation α hα cv
          (weightedSobolevAlphaGraph α hα A) (weightedSobolevAlphaGraph α hα A) := by
      exact congrArg (fun B : BoundedForm (AlphaFullFormDomain α) =>
        B (weightedSobolevAlphaGraph α hα A) (weightedSobolevAlphaGraph α hα A))
        (weightedFullAlphaSingularAnnihilationForm_neg unitConfigurationWeight
          unitConfigurationWeight_measurable (r := 1) (by norm_num)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα cv)
    change _ = ((∑ j : Fin 3, ⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A,
      numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A⟫_ℂ) +
      (((α⁻¹^2 : ℝ):ℂ))*⟪weightedSobolevNumberHalf A,weightedSobolevNumberHalf A⟫_ℂ+
      singularForm α hα (-cv) (weightedSobolevAlphaGraph α hα A) (weightedSobolevAlphaGraph α hα A)).re
    rw [weightedFullAlphaSingularHermitianForm_apply_annihilation,hs]
    have hsum : (∑ j : Fin 3, ⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A,
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A⟫_ℂ).re =
        ∑ j : Fin 3, ‖numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A‖^2 := by
      change Complex.reCLM (∑ j : Fin 3,
        ⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A,
          numberWeightedElectronSobolevComponent (sobolevFirstIndex j) A⟫_ℂ) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have hn : (⟪weightedSobolevNumberHalf A,weightedSobolevNumberHalf A⟫_ℂ).re =
        ‖weightedSobolevNumberHalf A‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hsum,hn,Complex.star_def,Complex.conj_re,Complex.neg_re]
    convert! h using 1
    change _ + α⁻¹^2*‖numberHalfMap.compLpL 2 volume (A.val zeroIndex)‖^2 + (-_ + -_) = _
    ring
  have he := congrArg (fun q : Spatial.Operators.AlgebraicForm WeightedSobolev => q G K)
    (hermitianForm_eq_of_energy_eq L R hL hR hd)
  exact he

end Spatial.Analysis
