import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeDilationEquivalence

/-! Selected-mode field covariance for the actual finite squeezing unitary.

The proof starts with the already constructed spatial dilation of the maximal
oscillator graph and then extends the physical occupation identities on the
original number-form graph.
-/

noncomputable section
open scoped InnerProductSpace Classical BigOperators

namespace StrongCoupling.Oscillator

theorem oneModeFieldCoordinates_dilation (d : ℝ) (hd : d < 1) (c : oneModeNumberDomain) :
    oneModeFieldCoordinates (oneModeDilationInput d hd c) =
      ((Real.sqrt (Real.sqrt (1 - d)))⁻¹ : ℂ) •
        oneModeDilationUnitary d hd (oneModeFieldCoordinates c) := by
  apply oneModeCoordinateUnitary.injective
  simp only [oneModeFieldCoordinates, oneModeCoordinateUnitary,
    LinearIsometryEquiv.symm_apply_apply, map_smul]
  rw [oneModeCoordinateGraph_dilation, fieldState_eq_position, spatialGraphDilation_position]
  simp only [oneModeDilationUnitary, oneModeCoordinateUnitary,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply, fieldState_eq_position, map_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem modeBlockVector_smul {K : Type*} {M : ℕ} (i : Fin M)
    (p : ({j : Fin M // j ≠ i} → ℕ) × K) (a : ℂ) (z : OneModeCoordinates) :
    modeBlockVector i p (a • z) = a • modeBlockVector i p z := by
  simp only [modeBlockVector, lp.single_smul, map_smul]

end StrongCoupling.Oscillator

namespace Spatial.Bosons
open StrongCoupling.Oscillator
variable {K : Type*} {M : ℕ}

theorem finiteModeFieldCovariance_occupation
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (i : Fin M) (x : Fin M ⊕ K →₀ ℕ) :
    ordinaryFieldHalfMap (b (Sum.inl i))
      (finiteModeDilationGraphMap b d hd (occupationNumberGraphVector b x)) =
      ((Real.sqrt (Real.sqrt (1 - d i)))⁻¹ : ℂ) •
        finiteModePhysicalDilation b d hd
          (ordinaryFieldHalfMap (b (Sum.inl i)) (occupationNumberGraphVector b x)) := by
  let m := (finiteModeOccupationEquiv M K x).1
  let j := (finiteModeOccupationEquiv M K x).2
  let c : oneModeNumberDomain := ⟨lp.single 2 (m i) (1 : ℂ), oneModeNumberDomain_single (m i)⟩
  let u := finiteModeDilationOccupationInput b d hd x
  let v := numberHalfWeightedInput (occupationNumberGraphVector b x)
  have hp := finiteModeDilationOccupationInput_profile b d hd x
  have ht := finiteMode_field_transformed_block b d hd i m j u
    (oneModeDilationInput (d i) (hd i) c) rfl hp
  have hsingle : HasModeProductCoefficients
      (fun l => lp.single 2 (m l) (1 : ℂ)) j (finiteModeCoordinateUnitary b v.val) := by
    have he := finiteModeCoordinateUnitary_occupation b m j
    have hx : (finiteModeOccupationEquiv M K).symm (m,j) = x :=
      (finiteModeOccupationEquiv M K).symm_apply_apply x
    rw [hx] at he
    change finiteModeCoordinateUnitary b (occupationFockVector b x) = _ at he
    have hv : v.val = occupationFockVector b x :=
      numberDomainEmbedding_occupationNumberGraphVector b x
    rw [hv]
    rw [he]
    intro p k
    have h := single_hasModeProductCoefficients m j p k
    by_cases hp : (p,k) = (m,j)
    · simpa only [lp.single_apply, Pi.single_apply, ite_eq_left hp] using h
    · simpa only [lp.single_apply, Pi.single_apply, ite_eq_right hp] using h
  have ho : finiteModeCoordinateUnitary b (Spatial.Bosons.ordinaryField (b (Sum.inl i)) v) =
      modeBlockVector i ((fun l : {l : Fin M // l ≠ i} => m l),j) (oneModeFieldCoordinates c) :=
    product_profile_unique (finiteMode_field_product_profile b i _ j v c rfl hsingle)
      (modeBlockVector_profile i m j (oneModeFieldCoordinates c))
  rw [oneModeFieldCoordinates_dilation, map_smul, LinearIsometryEquiv.symm_apply_apply,
    modeBlockVector_smul, map_smul, ← ho] at ht
  apply (finiteModeCoordinateUnitary b).injective
  rw [map_smul, finiteModePhysicalDilation_coordinates]
  exact ht

/-- Exact field covariance on the full original number-form domain. -/
theorem finiteModeFieldCovariance
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (i : Fin M) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (b (Sum.inl i)) (finiteModeDilationGraphMap b d hd u) =
      ((Real.sqrt (Real.sqrt (1 - d i)))⁻¹ : ℂ) •
        finiteModePhysicalDilation b d hd (ordinaryFieldHalfMap (b (Sum.inl i)) u) := by
  let L : PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
    (ordinaryFieldHalfMap (b (Sum.inl i))).comp (finiteModeDilationGraphMap b d hd)
  let R : PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
    ((Real.sqrt (Real.sqrt (1 - d i)))⁻¹ : ℂ) •
      (finiteModePhysicalDilation b d hd).toLinearIsometry.toContinuousLinearMap.comp
        (ordinaryFieldHalfMap (b (Sum.inl i)))
  have he : Set.EqOn L.toLinearMap R.toLinearMap (Set.range (occupationNumberGraphVector b)) := by
    rintro _ ⟨x, rfl⟩
    exact finiteModeFieldCovariance_occupation b d hd i x
  have hs := LinearMap.eqOn_span' he
  exact hs.closure L.continuous R.continuous ((occupationNumberGraph_span_dense b) u)

/-- Pulling the original number form through finite squeezing gives a
diagonal number form plus a finite positive field correction. -/
theorem finiteSqueezing_number_pairing
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (u v : PhononNumberFormGraph) :
    inner ℂ (numberHalfMap (finiteModeDilationGraphMap b d hd u))
      (numberHalfMap (finiteModeDilationGraphMap b d hd v)) =
      finiteModeDiagonalPairing b d u v + (1 / 4 : ℂ) *
        ∑ i : Fin M, ((d i / Real.sqrt (1 - d i) : ℝ) : ℂ) *
          inner ℂ (ordinaryFieldHalfMap (b (Sum.inl i)) u)
            (ordinaryFieldHalfMap (b (Sum.inl i)) v) := by
  have h := finiteModeDilation_pairing b d hd u v
  rw [finiteModeQuadraticPairing_apply] at h
  have ht (i : Fin M) : (d i : ℂ) *
      inner ℂ (ordinaryFieldHalfMap (b (Sum.inl i)) (finiteModeDilationGraphMap b d hd u))
        (ordinaryFieldHalfMap (b (Sum.inl i)) (finiteModeDilationGraphMap b d hd v)) =
      ((d i / Real.sqrt (1 - d i) : ℝ) : ℂ) *
        inner ℂ (ordinaryFieldHalfMap (b (Sum.inl i)) u)
          (ordinaryFieldHalfMap (b (Sum.inl i)) v) := by
    rw [finiteModeFieldCovariance, finiteModeFieldCovariance,
      inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      LinearIsometryEquiv.inner_map_map]
    have hs : ((Real.sqrt (Real.sqrt (1 - d i)) : ℂ)) ^ 2 =
        (Real.sqrt (1 - d i) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Real.sqrt_nonneg (1 - d i))
    push_cast
    rw [div_eq_mul_inv (d i : ℂ) (Real.sqrt (1 - d i) : ℂ)]
    calc
      _ = (d i : ℂ) * (((Real.sqrt (Real.sqrt (1 - d i)) : ℂ)) ^ 2)⁻¹ *
          inner ℂ (ordinaryFieldHalfMap (b (Sum.inl i)) u)
            (ordinaryFieldHalfMap (b (Sum.inl i)) v) := by
        rw [← inv_pow]
        ring
      _ = _ := by rw [hs]
  simp_rw [ht] at h
  exact sub_eq_iff_eq_add.mp h

end Spatial.Bosons
