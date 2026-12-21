import ExcitationUpperBound.Analysis.Translation.TranslatedSmearingIntegrationByParts
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph

/-! Actual translated fields after a bounded one-phonon map. Their weak
electron commutator is proved on the original full form domain. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)

def transformedTranslatedSmearing (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (x : Spatial.EuclideanSpace3) : Spatial.Bosons.OneBoson :=
  A (lpTranslation 2 (x+y) g)

theorem transformedTranslatedSmearing_continuous (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    Continuous (transformedTranslatedSmearing A y g) := by
  have ht : Continuous (fun a : Spatial.EuclideanSpace3 => lpTranslation 2 a g) :=
    Continuous.comp
      (g := fun p : Spatial.EuclideanSpace3 × Spatial.Bosons.OneBoson => lpTranslation 2 p.1 p.2)
      (f := fun a : Spatial.EuclideanSpace3 => (a,g))
      (continuous_lpTranslation 2 (by norm_num)) (continuous_id.prodMk continuous_const)
  exact A.continuous.comp (ht.comp (continuous_id.add continuous_const))

theorem transformedTranslatedSmearing_bound (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    ∀ᵐ x ∂volume, ‖transformedTranslatedSmearing A y g x‖ ≤ ‖A‖ * ‖g‖ := by
  filter_upwards [] with x
  change ‖A (lpTranslation 2 (x+y) g)‖ ≤ _
  simpa only [LinearIsometry.norm_map] using A.le_opNorm (lpTranslation 2 (x+y) g)

variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

def transformedTranslatedAnnihilation (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  configurationWeightedFullAnnihilation m hm hr hb hp (transformedTranslatedSmearing A y g)
    (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
    (transformedTranslatedSmearing_bound A y g)

def transformedTranslatedCreation (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) : NG →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  configurationWeightedFullCreation m hm hr hb hp (transformedTranslatedSmearing A y g)
    (transformedTranslatedSmearing_continuous A y g).aestronglyMeasurable
    (transformedTranslatedSmearing_bound A y g)

theorem transformedTranslatedAnnihilation_norm (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    ‖transformedTranslatedAnnihilation m hm hr hb hp A y g‖ ≤ (‖A‖ * ‖g‖) * r :=
  configurationWeightedFullAnnihilation_norm m hm hr hb hp _ _ _ (by positivity)

theorem transformedTranslatedCreation_norm (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) :
    ‖transformedTranslatedCreation m hm hr hb hp A y g‖ ≤ (‖A‖ * ‖g‖) * r :=
  configurationWeightedFullCreation_norm m hm hr hb hp _ _ _ (by positivity)

theorem transformedTranslatedField_pairing (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (s t : NG) :
    ⟪transformedTranslatedCreation m hm hr hb hp A y g s,
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from t).val⟫_ℂ =
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from s).val,
      transformedTranslatedAnnihilation m hm hr hb hp A y g t⟫_ℂ :=
  configurationWeightedFull_pairing m hm hr hb hp _ _ _ s t

theorem transformedTranslatedAnnihilation_compact_pairing (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (φ ψ : CompactSchwartzTest) (s t : PhononNumberFormGraph) :
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (CompactSchwartzTest.toLp 2 φ) s).val,
      transformedTranslatedAnnihilation m hm hr hb hp A y g
        (numberGraphProductInput (CompactSchwartzTest.toLp 2 ψ) t)⟫_ℂ =
    ∫ x, (star (φ.val x) * ψ.val x) *
      weightedSmearingPairingReal m hm hr hb hp s t (A (lpTranslation 2 (x+y) g)) := by
  rw [transformedTranslatedAnnihilation, configurationWeightedFullAnnihilation_product_pairing]
  apply integral_congr_ae
  filter_upwards [CompactSchwartzTest.toLp_ae 2 φ, CompactSchwartzTest.toLp_ae 2 ψ] with x hφ hψ
  rw [hφ, hψ, weightedSmearingPairingReal_apply]
  rfl

theorem transformedTranslatedCreation_compact_pairing (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (φ ψ : CompactSchwartzTest) (s t : PhononNumberFormGraph) :
    ⟪transformedTranslatedCreation m hm hr hb hp A y g
        (numberGraphProductInput (CompactSchwartzTest.toLp 2 φ) s),
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (CompactSchwartzTest.toLp 2 ψ) t).val⟫_ℂ =
    ∫ x, (star (φ.val x) * ψ.val x) *
      weightedSmearingPairingReal m hm hr hb hp s t (A (lpTranslation 2 (x+y) g)) := by
  rw [transformedTranslatedField_pairing]
  exact transformedTranslatedAnnihilation_compact_pairing m hm hr hb hp A y g φ ψ s t

private theorem compactConjugateProduct_derivative (φ ψ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.mul (CompactSchwartzTest.conj φ) ψ)).val x =
      star ((CompactSchwartzTest.coordinateDerivative j φ).val x)*ψ.val x+
        star (φ.val x)*(CompactSchwartzTest.coordinateDerivative j ψ).val x := by
  have hφ : DifferentiableAt ℝ φ.val x := (φ.val.smooth 1).differentiable (by simp) x
  have hψ : DifferentiableAt ℝ ψ.val x := (ψ.val.smooth 1).differentiable (by simp) x
  have hstar : fderiv ℝ (fun y => star (φ.val y)) x (momentumAxis j) =
      star (fderiv ℝ φ.val x (momentumAxis j)) := by
    rw [fderiv_star (𝕜 := ℝ) (f := (φ.val : Spatial.EuclideanSpace3 → ℂ)) (x := x)]
    rfl
  change fderiv ℝ (fun y => star (φ.val y)*ψ.val y) x (momentumAxis j) = _
  rw [fderiv_fun_mul hφ.star hψ]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hstar]
  change star (φ.val x)*(CompactSchwartzTest.coordinateDerivative j ψ).val x+
    ψ.val x*star ((CompactSchwartzTest.coordinateDerivative j φ).val x) = _
  ring

private theorem momentum_product_test_action (φ : CompactSchwartzTest)
    (s : PhononNumberFormGraph) (j : Fin 3) :
    electronMomentumCoordinate j (numberGraphProductMomentumInput φ s j) =
      (-Complex.I) • (show (physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (CompactSchwartzTest.toLp 2
          (CompactSchwartzTest.coordinateDerivative j φ)) s).val :=
  numberGraphProductMomentumInput_action φ s j

theorem transformedTranslatedField_product_momentum_pairing
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (φ ψ : CompactSchwartzTest) (s t : PhononNumberFormGraph) (j : Fin 3) :
    ⟪electronMomentumCoordinate j (numberGraphProductMomentumInput φ s j),
      transformedTranslatedAnnihilation m hm hr hb hp A y g
        (numberGraphProductInput (CompactSchwartzTest.toLp 2 ψ) t)⟫_ℂ -
    ⟪transformedTranslatedCreation m hm hr hb hp A y g
        (numberGraphProductInput (CompactSchwartzTest.toLp 2 φ) s),
      electronMomentumCoordinate j (numberGraphProductMomentumInput ψ t j)⟫_ℂ =
    Complex.I * (∫ x,
      (CompactSchwartzTest.coordinateDerivative j
        (CompactSchwartzTest.mul (CompactSchwartzTest.conj φ) ψ)).val x *
      weightedSmearingPairingReal m hm hr hb hp s t (A (lpTranslation 2 (x+y) g))) := by
  let f := fun x => weightedSmearingPairingReal m hm hr hb hp s t (A (lpTranslation 2 (x+y) g))
  have hf : Continuous f := translatedSmearingFunctional_continuous
    ((weightedSmearingPairingReal m hm hr hb hp s t).comp (A.restrictScalars ℝ)) y g
  let χ₁ := CompactSchwartzTest.mul (CompactSchwartzTest.conj (CompactSchwartzTest.coordinateDerivative j φ)) ψ
  let χ₂ := CompactSchwartzTest.mul (CompactSchwartzTest.conj φ) (CompactSchwartzTest.coordinateDerivative j ψ)
  have hi₁ : Integrable (fun x => χ₁.val x * f x) volume :=
    (χ₁.val.continuous.mul hf).integrable_of_hasCompactSupport χ₁.property.mul_right
  have hi₂ : Integrable (fun x => χ₂.val x * f x) volume :=
    (χ₂.val.continuous.mul hf).integrable_of_hasCompactSupport χ₂.property.mul_right
  have hsplit : (∫ x,
      (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.mul (CompactSchwartzTest.conj φ) ψ)).val x * f x) =
      (∫ x, χ₁.val x * f x) + (∫ x, χ₂.val x * f x) := by
    simp_rw [compactConjugateProduct_derivative, add_mul]
    exact integral_add hi₁ hi₂
  rw [momentum_product_test_action, momentum_product_test_action,
    inner_smul_left, inner_smul_right,
    transformedTranslatedAnnihilation_compact_pairing m hm hr hb hp,
    transformedTranslatedCreation_compact_pairing m hm hr hb hp]
  have hI : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [hI, hsplit]
  change Complex.I * (∫ x, χ₁.val x * f x) - (-Complex.I) * (∫ x, χ₂.val x * f x) = _
  ring

theorem transformedTranslatedAnnihilation_band_momentum_product
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (φ ψ : CompactSchwartzTest) (s t : PhononNumberFormGraph) :
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
        numberGraphProductInput (CompactSchwartzTest.toLp 2 φ) s).val,
      transformedTranslatedAnnihilation m hm hr hb hp A y
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL)
        (numberGraphProductInput (CompactSchwartzTest.toLp 2 ψ) t)⟫_ℂ =
    -Complex.I * ∑ j : Fin 3,
      (⟪electronMomentumCoordinate j (numberGraphProductMomentumInput φ s j),
        transformedTranslatedAnnihilation m hm hr hb hp A y (inverseNormCutoffDivergenceField c L M hL j)
          (numberGraphProductInput (CompactSchwartzTest.toLp 2 ψ) t)⟫_ℂ -
      ⟪transformedTranslatedCreation m hm hr hb hp A y (inverseNormCutoffDivergenceField c L M hL j)
          (numberGraphProductInput (CompactSchwartzTest.toLp 2 φ) s),
        electronMomentumCoordinate j (numberGraphProductMomentumInput ψ t j)⟫_ℂ) := by
  rw [transformedTranslatedAnnihilation_compact_pairing]
  have h := translatedSmearingFunctional_band_integration_by_parts
    ((weightedSmearingPairingReal m hm hr hb hp s t).comp (A.restrictScalars ℝ)) y c L M hL hLM
    (CompactSchwartzTest.mul (CompactSchwartzTest.conj φ) ψ)
  change (∫ x, (star (φ.val x) * ψ.val x) *
    weightedSmearingPairingReal m hm hr hb hp s t
      (A (lpTranslation 2 (x+y)
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM) - physicalInverseNormCutoffSmearing c L hL)))) = _ at h
  rw [h]
  simp_rw [transformedTranslatedField_product_momentum_pairing m hm hr hb hp]
  rw [← Finset.mul_sum]
  simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rfl

def transformedAnnihilationForm (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) : BoundedForm Spatial.Bosons.FreeFormDomain :=
  Spatial.Operators.operatorBoundedForm
    (Spatial.Bosons.freeFormDomainInclusion.adjoint.comp
      ((transformedTranslatedAnnihilation m hm hr hb hp A y g).comp freeFormNumberMap))

@[simp] theorem transformedAnnihilationForm_apply (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (s t : Spatial.Bosons.FreeFormDomain) :
    transformedAnnihilationForm m hm hr hb hp A y g s t =
      ⟪Spatial.Bosons.freeFormDomainInclusion s,
        transformedTranslatedAnnihilation m hm hr hb hp A y g (freeFormNumberMap t)⟫_ℂ := by
  rw [transformedAnnihilationForm, Spatial.Operators.operatorBoundedForm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

def transformedMomentumForm (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (j : Fin 3) : BoundedForm Spatial.Bosons.FreeFormDomain :=
  Spatial.Operators.operatorBoundedForm
    ((freeFormMomentumMap j).adjoint.comp
      ((transformedTranslatedAnnihilation m hm hr hb hp A y g).comp freeFormNumberMap) -
    ((transformedTranslatedCreation m hm hr hb hp A y g).comp freeFormNumberMap).adjoint.comp
      (freeFormMomentumMap j))

@[simp] theorem transformedMomentumForm_apply (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (j : Fin 3) (s t : Spatial.Bosons.FreeFormDomain) :
    transformedMomentumForm m hm hr hb hp A y g j s t =
      ⟪freeFormMomentumMap j s,
        transformedTranslatedAnnihilation m hm hr hb hp A y g (freeFormNumberMap t)⟫_ℂ -
      ⟪transformedTranslatedCreation m hm hr hb hp A y g (freeFormNumberMap s),
        freeFormMomentumMap j t⟫_ℂ := by
  rw [transformedMomentumForm, Spatial.Operators.operatorBoundedForm_apply,
    sub_apply, inner_sub_right]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

private def finiteParticleNumberGraphInput (v : Spatial.Bosons.BosonicFockSpace)
    (hv : v ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) : PhononNumberFormGraph :=
  ⟨v,(Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ))) hv⟩

private theorem finiteParticleNumberGraphInput_embedding (v : Spatial.Bosons.BosonicFockSpace)
    (hv : v ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteParticleNumberGraphInput v hv) = v := by
  rw [numberDomainEmbedding_apply]
  rfl

private theorem smoothProductForm_numberGraph (φ : SmoothScalarTest) (v : Spatial.Bosons.BosonicFockSpace)
    (hv : v ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    freeFormNumberMap (smoothProductFormInput φ v hv) =
      numberGraphProductInput φ.toL2 (finiteParticleNumberGraphInput v hv) := by
  apply Subtype.ext
  rw [freeFormNumberMap_ambient,smoothProductFormInput_ambient,numberGraphProductInput_ambient,
    finiteParticleNumberGraphInput_embedding]

private theorem smoothProductForm_momentum (φ : SmoothScalarTest) (v : Spatial.Bosons.BosonicFockSpace)
    (hv : v ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (j : Fin 3) :
    freeFormMomentumMap j (smoothProductFormInput φ v hv) =
      electronMomentumCoordinate j (numberGraphProductMomentumInput
        (CompactSchwartzTest.ofSmoothScalarTest φ) (finiteParticleNumberGraphInput v hv) j) := by
  change electronMomentumCoordinate j (freeFormMomentumInputLinear j (smoothProductFormInput φ v hv)) = _
  congr 1
  apply Subtype.ext
  change (show freeFormOperator.domain from smoothProductFormInput φ v hv).val =
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.ofSmoothScalarTest φ)) (finiteParticleNumberGraphInput v hv)).val
  rw [← freeFormDomainInclusion_apply,smoothProductFormInput_ambient,numberGraphProductInput_ambient,
    finiteParticleNumberGraphInput_embedding,CompactSchwartzTest.ofSmoothScalarTest_toLp_two]

private theorem transformedAnnihilationForm_band_product
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (φ ψ : SmoothScalarTest) (v w : Spatial.Bosons.BosonicFockSpace)
    (hv : v ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hw : w ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    transformedAnnihilationForm m hm hr hb hp A y
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
      (smoothProductFormInput φ v hv) (smoothProductFormInput ψ w hw) =
    ((-Complex.I) • ∑ j : Fin 3, transformedMomentumForm m hm hr hb hp A y
      (inverseNormCutoffDivergenceField c L M hL j) j)
      (smoothProductFormInput φ v hv) (smoothProductFormInput ψ w hw) := by
  have h := transformedTranslatedAnnihilation_band_momentum_product m hm hr hb hp A y c L M hL hLM
    (CompactSchwartzTest.ofSmoothScalarTest φ) (CompactSchwartzTest.ofSmoothScalarTest ψ)
    (finiteParticleNumberGraphInput v hv) (finiteParticleNumberGraphInput w hw)
  simp only [CompactSchwartzTest.ofSmoothScalarTest_toLp_two] at h
  rw [← smoothProductForm_numberGraph φ v hv,← smoothProductForm_numberGraph ψ w hw,freeFormNumberMap_ambient] at h
  simp_rw [← smoothProductForm_momentum φ v hv,← smoothProductForm_momentum ψ w hw] at h
  simpa only [transformedAnnihilationForm_apply,transformedMomentumForm_apply,
    smul_apply,sum_apply,smul_eq_mul] using h

/-- Weak electron integration by parts extends to the ENTIRE original
complete form domain. No number-domain assumption is imposed on P_x t. -/
theorem transformedAnnihilationForm_band
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    transformedAnnihilationForm m hm hr hb hp A y
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) =
    (-Complex.I) • ∑ j : Fin 3, transformedMomentumForm m hm hr hb hp A y
      (inverseNormCutoffDivergenceField c L M hL j) j := by
  let B := transformedAnnihilationForm m hm hr hb hp A y
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
  let C := (-Complex.I) • ∑ j : Fin 3, transformedMomentumForm m hm hr hb hp A y
    (inverseNormCutoffDivergenceField c L M hL j) j
  let d : BoundedForm Spatial.Bosons.FreeFormDomain := B-C
  have hgen (s : Spatial.Bosons.FreeFormDomain) (hs : s ∈ smoothProductFormInputs)
      (t : Spatial.Bosons.FreeFormDomain) (ht : t ∈ smoothProductFormInputs) : d s t = 0 := by
    rcases hs with ⟨φ,v,hv,rfl⟩
    rcases ht with ⟨ψ,w,hw,rfl⟩
    change B _ _-C _ _ = 0
    exact sub_eq_zero.mpr (transformedAnnihilationForm_band_product m hm hr hb hp A y c L M hL hLM φ ψ v w hv hw)
  have hsgen (s : Spatial.Bosons.FreeFormDomain) (hs : s ∈ smoothProductFormInputs) :
      Submodule.span ℂ smoothProductFormInputs ≤ (d s).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro t ht
    exact hgen s hs t ht
  apply form_dense_determination B C _ dense_span_smoothProductFormInputs
  intro s hs t ht
  have houter : Submodule.span ℂ smoothProductFormInputs ≤ (d.flip t).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    change d v t = 0
    have hh := hsgen v hv ht
    change d v t = 0 at hh
    exact hh
  have hzero := houter hs
  change d s t = 0 at hzero
  change B s t = C s t
  exact sub_eq_zero.mp hzero

end Spatial.Analysis
