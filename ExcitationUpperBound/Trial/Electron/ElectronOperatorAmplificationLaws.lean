import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplification

/-! Naturality, independence of the residual basis and adjoints for the
actual scalar-electron amplification. These identities permit number
graph lifts without changing the physical ambient carrier. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {I J H K Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
local notation "BH" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)
local notation "BK" => Lp K 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Equality on genuine scalar electron tensors determines a bounded map. -/
theorem electronBoundedMap_ext (b : HilbertBasis I ℂ H) (L M : BH →L[ℂ] Z)
    (h : ∀ (i : I) (f : Spatial.OnePhonon),
      L (residualElectronBasisLift (b i) f) = M (residualElectronBasisLift (b i) f)) :
    L = M := by
  apply ContinuousLinearMap.ext
  intro f
  let c := (electronCoefficientUnitary b).symm f
  have hs := residualElectronCoordinateIsometry_hasSum b.orthonormal c
  have he : residualElectronCoordinateIsometry b.orthonormal c = f :=
    (electronCoefficientUnitary b).apply_symm_apply f
  rw [he] at hs
  have hl := hs.mapL L
  have hm := hs.mapL M
  simp only [h] at hl
  exact hl.unique hm

/-- Amplification is independent of the Hilbert basis used to construct it. -/
theorem electronOperatorAmplification_basis_independent
    (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ H)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    electronOperatorAmplification b A = electronOperatorAmplification c A := by
  apply electronBoundedMap_ext b
  intro i f
  rw [← electronTensor_eq_basisLift, electronOperatorAmplification_tensor,
    electronOperatorAmplification_tensor]

/-- Every bounded operation on the residual factor commutes with the
electron action, including the embedding of a number graph. -/
theorem electronOperatorAmplification_naturality
    (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ K)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (T : H →L[ℂ] K) :
    (electronOperatorAmplification c A).comp (Spatial.Bosons.amplify volume T) =
      (Spatial.Bosons.amplify volume T).comp (electronOperatorAmplification b A) := by
  apply electronBoundedMap_ext b
  intro i f
  rw [← electronTensor_eq_basisLift]
  simp only [ContinuousLinearMap.comp_apply, Spatial.Bosons.amplify_tensor,
    electronOperatorAmplification_tensor]

set_option maxHeartbeats 1000000 in
theorem electronOperatorAmplification_inner_adjoint
    (b : HilbertBasis I ℂ H) (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon)
    (f g : BH) :
    ⟪electronOperatorAmplification b A f, g⟫_ℂ =
      ⟪f, electronOperatorAmplification b A.adjoint g⟫_ℂ := by
  let c := (electronCoefficientUnitary b).symm f
  let d := (electronCoefficientUnitary b).symm g
  have hf : electronCoefficientUnitary b c = f := (electronCoefficientUnitary b).apply_symm_apply f
  have hg : electronCoefficientUnitary b d = g := (electronCoefficientUnitary b).apply_symm_apply g
  have hl := lp.hasSum_inner (𝕜 := ℂ) (hilbertSumMap (J := I) A c) d
  have hr := lp.hasSum_inner (𝕜 := ℂ) c (hilbertSumMap (J := I) A.adjoint d)
  have hterm : (fun i : I => ⟪hilbertSumMap A c i, d i⟫_ℂ) =
      (fun i : I => ⟪c i, hilbertSumMap A.adjoint d i⟫_ℂ) := by
    funext i
    exact (ContinuousLinearMap.adjoint_inner_right A (c i) (d i)).symm
  rw [hterm] at hl
  calc
    _ = ⟪hilbertSumMap (J := I) A c, d⟫_ℂ := by
      rw [electronOperatorAmplification_apply, ← hg, LinearIsometryEquiv.inner_map_map]
    _ = ⟪c, hilbertSumMap (J := I) A.adjoint d⟫_ℂ := hl.unique hr
    _ = _ := by
      rw [electronOperatorAmplification_apply, ← hf, LinearIsometryEquiv.inner_map_map]

/-- Adjoint formation commutes with amplification on the actual Bochner carrier. -/
theorem electronOperatorAmplification_adjoint
    (b : HilbertBasis I ℂ H) (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    (electronOperatorAmplification b A).adjoint = electronOperatorAmplification b A.adjoint := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact electronOperatorAmplification_inner_adjoint b A f g

end Spatial.Analysis
