import ExcitationUpperBound.Analysis.HilbertSumBoundedForms
import ExcitationUpperBound.Fock.FiniteModeElectronGraph
import ExcitationUpperBound.Pekar.Electron.ReducedInverseSquareRoot
import StrongCoupling.Spatial.Fock.Amplification

/-!
# Electron operators on the actual vector-valued L² space

The existing complete coefficient isometry amplifies scalar electron
operators. All statements concern the original Bochner L² carrier. The
Sobolev lift retains every genuine weak derivative coordinate.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "B" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)

/-- The original residual-coordinate isometry, with its proved surjectivity. -/
def electronCoefficientUnitary (b : HilbertBasis I ℂ H) :
    lp (fun _ : I => Spatial.OnePhonon) 2 ≃ₗᵢ[ℂ] B :=
  LinearIsometryEquiv.ofSurjective (residualElectronCoordinateIsometry b.orthonormal)
    (residualElectronCoordinateIsometry_surjective b)

theorem electronCoefficientUnitary_apply (b : HilbertBasis I ℂ H)
    (f : lp (fun _ : I => Spatial.OnePhonon) 2) :
    electronCoefficientUnitary b f = residualElectronCoordinateIsometry b.orthonormal f := rfl

/-- A⊗I, defined on the original electron-vector L² space. -/
def electronOperatorAmplification (b : HilbertBasis I ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) : B →L[ℂ] B :=
  (electronCoefficientUnitary b).toLinearIsometry.toContinuousLinearMap.comp
    ((hilbertSumMap A).comp
      (electronCoefficientUnitary b).symm.toLinearIsometry.toContinuousLinearMap)

theorem electronOperatorAmplification_apply (b : HilbertBasis I ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (f : B) :
    electronOperatorAmplification b A f =
      electronCoefficientUnitary b (hilbertSumMap A ((electronCoefficientUnitary b).symm f)) := rfl

theorem electronOperatorAmplification_coordinates (b : HilbertBasis I ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (f : B) (i : I) :
    (electronCoefficientUnitary b).symm (electronOperatorAmplification b A f) i =
      A ((electronCoefficientUnitary b).symm f i) := by
  rw [electronOperatorAmplification_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem electronOperatorAmplification_norm_le (b : HilbertBasis I ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    ‖electronOperatorAmplification b A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [electronOperatorAmplification_apply, LinearIsometryEquiv.norm_map]
  have h : ‖hilbertSumMap (J := I) A‖ ≤ ‖A‖ :=
    lp.norm_mapCLM_le 2 (fun _ : I => A) (norm_nonneg A) (fun _ => le_rfl)
  exact ((hilbertSumMap A).le_opNorm _).trans
    (by simpa only [LinearIsometryEquiv.norm_map] using
      (mul_le_mul_of_nonneg_right h (norm_nonneg ((electronCoefficientUnitary b).symm f))))

theorem electronOperatorAmplification_comp (b : HilbertBasis I ℂ H)
    (A C : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    electronOperatorAmplification b (A.comp C) =
      (electronOperatorAmplification b A).comp (electronOperatorAmplification b C) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (electronCoefficientUnitary b).symm.injective
  apply lp.ext
  funext i
  simp only [electronOperatorAmplification_coordinates, ContinuousLinearMap.comp_apply]

theorem electronOperatorAmplification_basisLift (b : HilbertBasis I ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (i : I) (f : Spatial.OnePhonon) :
    electronOperatorAmplification b A (residualElectronBasisLift (b i) f) =
      residualElectronBasisLift (b i) (A f) := by
  classical
  have hs (g : Spatial.OnePhonon) :
      electronCoefficientUnitary b (lp.single 2 i g) = residualElectronBasisLift (b i) g :=
    (residualElectronBasisIsometry_orthogonal b.orthonormal).linearIsometry_apply_single g
  rw [← hs f, electronOperatorAmplification_apply, LinearIsometryEquiv.symm_apply_apply, ← hs (A f)]
  congr 1
  apply lp.ext
  funext j
  change A ((lp.single 2 i f : lp (fun _ : I => Spatial.OnePhonon) 2) j) =
    (lp.single 2 i (A f) : lp (fun _ : I => Spatial.OnePhonon) 2) j
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, h]

theorem electronTensor_eq_basisLift (f : Spatial.OnePhonon) (v : H) :
    Spatial.Bosons.tensorEmbedding volume f v = residualElectronBasisLift v f := by
  apply Lp.ext
  exact (Spatial.Bosons.tensorEmbedding_ae volume f v).trans (residualElectronBasisLift_ae v f).symm

/-- The amplified operator acts on the electron factor of every actual tensor. -/
theorem electronOperatorAmplification_tensor (b : HilbertBasis I ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (f : Spatial.OnePhonon) (v : H) :
    electronOperatorAmplification b A (Spatial.Bosons.tensorEmbedding volume f v) =
      Spatial.Bosons.tensorEmbedding volume (A f) v := by
  have hleft := (b.hasSum_repr v).mapL
    ((electronOperatorAmplification b A).comp (Spatial.Bosons.tensorEmbedding volume f))
  have hright := (b.hasSum_repr v).mapL (Spatial.Bosons.tensorEmbedding volume (A f))
  have he : (fun i => ((electronOperatorAmplification b A).comp
      (Spatial.Bosons.tensorEmbedding volume f)) (b.repr v i • b i)) =
      (fun i => Spatial.Bosons.tensorEmbedding volume (A f) (b.repr v i • b i)) := by
    funext i
    simp only [ContinuousLinearMap.comp_apply, map_smul, electronTensor_eq_basisLift,
      electronOperatorAmplification_basisLift]
  rw [he] at hleft
  exact hleft.unique hright

/-- The coefficientwise scalar Sobolev lift. -/
def electronSobolevCoefficientLift (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    B →L[ℂ] lp (fun _ : I => SobolevWeakSpace 1) 2 :=
  (hilbertSumMap T).comp
    (electronCoefficientUnitary b).symm.toLinearIsometry.toContinuousLinearMap

theorem electronSobolevCoefficientLift_component (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (f : B) (β : SobolevMultiIndex 1) :
    pekarResidualGraphComponent b.orthonormal (electronSobolevCoefficientLift b T f) β =
      electronOperatorAmplification b ((sobolevCoordinateCLM 1 β).comp T) f := by
  change electronCoefficientUnitary b _ = electronCoefficientUnitary b _
  congr 1

/-- The amplified scalar H¹ lift takes values in the original vector weak H¹ graph. -/
def electronSobolevAmplification (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) :
    B →L[ℂ] ResidualElectronSobolevSpace H where
  toFun f := ⟨WithLp.toLp 2 (fun β =>
    electronOperatorAmplification b ((sobolevCoordinateCLM 1 β).comp T) f), by
      apply (mem_residualElectronSobolevGraph _).mpr
      intro β φ v
      simpa only [electronSobolevCoefficientLift_component] using
        (pekarResidualGraphComponent_weak_identity b.orthonormal
          (electronSobolevCoefficientLift b T f) β φ v)⟩
  map_add' f g := by
    apply Subtype.ext
    apply PiLp.ext
    intro β
    exact map_add _ f g
  map_smul' c f := by
    apply Subtype.ext
    apply PiLp.ext
    intro β
    exact map_smul _ c f
  cont := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi (fun β => (electronOperatorAmplification b
        ((sobolevCoordinateCLM 1 β).comp T)).continuous))

/-- Each component is exactly the amplified scalar weak derivative. -/
theorem electronSobolevAmplification_component (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (f : B) (β : SobolevMultiIndex 1) :
    (electronSobolevAmplification b T f).val β =
      electronOperatorAmplification b ((sobolevCoordinateCLM 1 β).comp T) f := rfl

theorem electronSobolevAmplification_component_norm_le (b : HilbertBasis I ℂ H)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (f : B) (β : SobolevMultiIndex 1) :
    ‖(electronSobolevAmplification b T f).val β‖ ≤
      ‖(sobolevCoordinateCLM 1 β).comp T‖ * ‖f‖ :=
  ((electronOperatorAmplification b _).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (electronOperatorAmplification_norm_le b _) (norm_nonneg f))

end Spatial.Analysis
