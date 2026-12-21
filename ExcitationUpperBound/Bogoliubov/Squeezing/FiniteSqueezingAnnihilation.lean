import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingFieldCovariance
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Analysis.Oscillator.OneMode.Transform

/-! Exact annihilator covariance for the actual finite squeezing unitary,
first on physical occupation vectors and then on the original number graph. -/

noncomputable section
open scoped InnerProductSpace Classical BigOperators

namespace StrongCoupling.Oscillator

def squeezingAnnihilationCoefficient (d : ℝ) : ℝ :=
  ((Real.sqrt (Real.sqrt (1-d)))⁻¹ + Real.sqrt (Real.sqrt (1-d)))/2

def squeezingCreationCoefficient (d : ℝ) : ℝ :=
  ((Real.sqrt (Real.sqrt (1-d)))⁻¹ - Real.sqrt (Real.sqrt (1-d)))/2

theorem oneModeAnnihilationCoordinates_squeezing (d : ℝ) (hd : d<1)
    (c : oneModeNumberDomain) :
    oneModeAnnihilationCoordinates (oneModeDilationInput d hd c) =
      (squeezingAnnihilationCoefficient d : ℂ) •
        oneModeDilationUnitary d hd (oneModeAnnihilationCoordinates c) +
      (squeezingCreationCoefficient d : ℂ) •
        oneModeDilationUnitary d hd (oneModeCreationCoordinates c) := by
  exact oneModeAnnihilationCoordinates_dilation d hd c

theorem modeBlockVector_add {K : Type*} {M : ℕ} (i : Fin M)
    (p : ({j : Fin M // j≠i} → ℕ) × K) (z w : OneModeCoordinates) :
    modeBlockVector i p (z+w)=modeBlockVector i p z+modeBlockVector i p w := by
  simp only [modeBlockVector, lp.single_add, map_add]

end StrongCoupling.Oscillator

namespace Spatial.Bosons
open StrongCoupling.Oscillator
variable {K : Type*} {M : ℕ}

private theorem occupation_has_single_mode_profile
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson) (x : Fin M ⊕ K →₀ ℕ) :
    HasModeProductCoefficients
      (fun l => lp.single 2 ((finiteModeOccupationEquiv M K x).1 l) (1 : ℂ))
      (finiteModeOccupationEquiv M K x).2
      (finiteModeCoordinateUnitary b
        (numberHalfWeightedInput (occupationNumberGraphVector b x)).val) := by
  let m := (finiteModeOccupationEquiv M K x).1
  let j := (finiteModeOccupationEquiv M K x).2
  have he := finiteModeCoordinateUnitary_occupation b m j
  have hx : (finiteModeOccupationEquiv M K).symm (m,j)=x :=
    (finiteModeOccupationEquiv M K).symm_apply_apply x
  rw [hx] at he
  change finiteModeCoordinateUnitary b (occupationFockVector b x)=_ at he
  have hv : (numberHalfWeightedInput (occupationNumberGraphVector b x)).val=
      occupationFockVector b x := numberDomainEmbedding_occupationNumberGraphVector b x
  rw [hv, he]
  intro p k
  have h := single_hasModeProductCoefficients m j p k
  by_cases hp : (p,k)=(m,j)
  · simpa only [lp.single_apply, Pi.single_apply, ite_eq_left hp] using h
  · simpa only [lp.single_apply, Pi.single_apply, ite_eq_right hp] using h

theorem finiteModeAnnihilationCovariance_occupation
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i<1) (i : Fin M) (x : Fin M ⊕ K →₀ ℕ) :
    ordinaryAnnihilationHalfMap (b (Sum.inl i))
      (finiteModeDilationGraphMap b d hd (occupationNumberGraphVector b x)) =
      (squeezingAnnihilationCoefficient (d i) : ℂ) • finiteModePhysicalDilation b d hd
        (ordinaryAnnihilationHalfMap (b (Sum.inl i)) (occupationNumberGraphVector b x)) +
      (squeezingCreationCoefficient (d i) : ℂ) • finiteModePhysicalDilation b d hd
        (ordinaryCreationHalfMap (b (Sum.inl i)) (occupationNumberGraphVector b x)) := by
  let m := (finiteModeOccupationEquiv M K x).1
  let j := (finiteModeOccupationEquiv M K x).2
  let c : oneModeNumberDomain := ⟨lp.single 2 (m i) (1 : ℂ), oneModeNumberDomain_single (m i)⟩
  let u := finiteModeDilationOccupationInput b d hd x
  let v := numberHalfWeightedInput (occupationNumberGraphVector b x)
  have ht := finiteMode_annihilation_transformed_block b d hd i m j u
    (oneModeDilationInput (d i) (hd i) c) rfl (finiteModeDilationOccupationInput_profile b d hd x)
  have hp := occupation_has_single_mode_profile b x
  have ha : finiteModeCoordinateUnitary b (ordinaryAnnihilationHalfMap (b (Sum.inl i))
      (occupationNumberGraphVector b x)) =
      modeBlockVector i ((fun l : {l : Fin M // l≠i} => m l),j)
        (oneModeAnnihilationCoordinates c) :=
    product_profile_unique (finiteMode_annihilation_product_profile b i _ j v c rfl hp)
      (modeBlockVector_profile i m j (oneModeAnnihilationCoordinates c))
  have hc : finiteModeCoordinateUnitary b (ordinaryCreationHalfMap (b (Sum.inl i))
      (occupationNumberGraphVector b x)) =
      modeBlockVector i ((fun l : {l : Fin M // l≠i} => m l),j)
        (oneModeCreationCoordinates c) :=
    product_profile_unique (finiteMode_creation_product_profile b i _ j v c rfl hp)
      (modeBlockVector_profile i m j (oneModeCreationCoordinates c))
  rw [oneModeAnnihilationCoordinates_squeezing, map_add, map_smul, map_smul,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    modeBlockVector_add, modeBlockVector_smul, modeBlockVector_smul,
    map_add, map_smul, map_smul, ← ha, ← hc] at ht
  apply (finiteModeCoordinateUnitary b).injective
  rw [map_add, map_smul, map_smul, finiteModePhysicalDilation_coordinates,
    finiteModePhysicalDilation_coordinates]
  exact ht

/-- Full original number-form-domain annihilation covariance. -/
theorem finiteModeAnnihilationCovariance
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i<1) (i : Fin M) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap (b (Sum.inl i)) (finiteModeDilationGraphMap b d hd u) =
      (squeezingAnnihilationCoefficient (d i) : ℂ) • finiteModePhysicalDilation b d hd
        (ordinaryAnnihilationHalfMap (b (Sum.inl i)) u) +
      (squeezingCreationCoefficient (d i) : ℂ) • finiteModePhysicalDilation b d hd
        (ordinaryCreationHalfMap (b (Sum.inl i)) u) := by
  let L := (ordinaryAnnihilationHalfMap (b (Sum.inl i))).comp (finiteModeDilationGraphMap b d hd)
  let R : PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
    (squeezingAnnihilationCoefficient (d i) : ℂ) •
      (finiteModePhysicalDilation b d hd).toLinearIsometry.toContinuousLinearMap.comp
        (ordinaryAnnihilationHalfMap (b (Sum.inl i))) +
    (squeezingCreationCoefficient (d i) : ℂ) •
      (finiteModePhysicalDilation b d hd).toLinearIsometry.toContinuousLinearMap.comp
        (ordinaryCreationHalfMap (b (Sum.inl i)))
  have he : Set.EqOn L.toLinearMap R.toLinearMap (Set.range (occupationNumberGraphVector b)) := by
    rintro _ ⟨x,rfl⟩
    exact finiteModeAnnihilationCovariance_occupation b d hd i x
  exact (LinearMap.eqOn_span' he).closure L.continuous R.continuous
    ((occupationNumberGraph_span_dense b) u)

end Spatial.Bosons
