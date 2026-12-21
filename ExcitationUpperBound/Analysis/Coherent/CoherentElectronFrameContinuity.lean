import ExcitationUpperBound.Fock.FiniteModeElectronGraph
import ExcitationUpperBound.Fock.CoherentFrameContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong continuity of the actual moving Fock frame on electron Bochner L².
The common majorant is exactly 4‖U(x)‖²; no graph regularity is assumed here. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The required lift of a strongly continuous unitary frame to the electron L² space. -/
theorem continuous_electron_compLp_unitary_frame
    (T : Spatial.EuclideanSpace3 → E ≃ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u))
    (U : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y => (T y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U) := by
  let A (y : Spatial.EuclideanSpace3) : Lp E 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp E 2 (volume : Measure Spatial.EuclideanSpace3) :=
    (T y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
  apply continuous_iff_continuousAt.mpr
  intro y₀
  change Tendsto (fun y => A y U) (𝓝 y₀) (𝓝 (A y₀ U))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f (y : Spatial.EuclideanSpace3) (x : Spatial.EuclideanSpace3) : ℝ :=
    ‖T y (U x)-T y₀ (U x)‖^2
  have hf (y) : AEStronglyMeasurable (f y) volume :=
    (((T y).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable).sub
      ((T y₀).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable)).norm.pow 2
  have hb (y) : ∀ᵐ x ∂volume, ‖f y x‖ ≤ 4*‖U x‖^2 := by
    filter_upwards [] with x
    have h := norm_sub_le (T y (U x)) (T y₀ (U x))
    rw [(T y).norm_map,(T y₀).norm_map] at h
    change ‖‖T y (U x)-T y₀ (U x)‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (T y (U x)-T y₀ (U x)),norm_nonneg (U x)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun y => f y x) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    filter_upwards [] with x
    have ht : Tendsto (fun y => T y (U x)) (𝓝 y₀) (𝓝 (T y₀ (U x))) := (hT (U x)).continuousAt
    have hc : Tendsto (fun _ : Spatial.EuclideanSpace3 => T y₀ (U x)) (𝓝 y₀)
        (𝓝 (T y₀ (U x))) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (ht.sub hc).norm.pow 2
  have hint := tendsto_integral_filter_of_dominated_convergence (fun x => 4*‖U x‖^2)
    (Eventually.of_forall hf) (Eventually.of_forall hb)
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)).const_mul 4)
    hlim
  have he (y) : ‖A y U-A y₀ U‖^2 = ∫ x, f y x ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A y U) (A y₀ U),
      (T y).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U,
      (T y₀).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U] with x hs hy h₀
    change (A y U-A y₀ U) x = A y U x - A y₀ U x at hs
    change A y U x = T y (U x) at hy
    change A y₀ U x = T y₀ (U x) at h₀
    rw [hs,hy,h₀]
  have hs : Tendsto (fun y => ‖A y U-A y₀ U‖^2) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    simpa only [he,integral_zero] using hint
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs.sqrt

/-- The amplified unitary preserves the original electron L² norm exactly. -/
theorem electron_compLp_unitary_norm (T : E ≃ₗᵢ[ℂ] E)
    (U : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U‖ = ‖U‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg U)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U] with x hx
  rw [hx]
  change ‖T (U x)‖^2 = ‖U x‖^2
  rw [T.norm_map]

/-- The same physical unitary acts simultaneously on the value and all weak derivatives. -/
def residualElectronSobolevFrameValue (T : E ≃ₗᵢ[ℂ] E) (G : ResidualElectronSobolevSpace E) :
    ResidualElectronSobolevSpace E :=
  ⟨WithLp.toLp 2 (fun β => T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β)),
    (mem_residualElectronSobolevGraph _).mpr
      (residualElectronWeakGraph_map T.toContinuousLinearEquiv.toContinuousLinearMap
        (fun β => G.val β) ((mem_residualElectronSobolevGraph G.val).mp G.property))⟩

def residualElectronSobolevFrame (T : E ≃ₗᵢ[ℂ] E) :
    ResidualElectronSobolevSpace E →ₗᵢ[ℂ] ResidualElectronSobolevSpace E where
  toFun := residualElectronSobolevFrameValue T
  map_add' G H := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    change T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β+H.val β) = _
    exact map_add _ _ _
  map_smul' c G := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    change T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (c • G.val β) = _
    exact map_smul _ _ _
  norm_map' G := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg G)).mp
    rw [residualElectronSobolevSpace_norm_sq,residualElectronSobolevSpace_norm_sq]
    apply Finset.sum_congr rfl
    intro β _
    change ‖T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β)‖^2 = _
    rw [electron_compLp_unitary_norm]

theorem continuous_residualElectronSobolevFrame
    (T : Spatial.EuclideanSpace3 → E ≃ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u)) (G : ResidualElectronSobolevSpace E) :
    Continuous (fun y => residualElectronSobolevFrame (T y) G) := by
  have hc : Continuous (fun y : Spatial.EuclideanSpace3 => WithLp.toLp 2
      (fun β : SobolevMultiIndex 1 =>
        (T y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun β =>
      continuous_electron_compLp_unitary_frame T hT (G.val β)))
  exact hc.subtype_mk _

open Spatial.Bosons
variable {J : Type*}

/-- Continuity of the precise inverse coherent frame on the physical electron H¹ graph. -/
theorem continuous_coherentInverseFrame_electronGraph (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      residualElectronSobolevFrame (secondQuantization b (oneBosonModulation y)).symm G) :=
  continuous_residualElectronSobolevFrame _ (continuous_secondQuantization_modulation_inverse b) G

/-- The same inverse frame is continuous on the original electron L²(number-half graph). -/
theorem continuous_coherentInverseFrame_electronNumberGraph (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume U) :=
  continuous_electron_compLp_unitary_frame _ (continuous_secondQuantizationNumberGraph_modulation_inverse b) U

end Spatial.Analysis
