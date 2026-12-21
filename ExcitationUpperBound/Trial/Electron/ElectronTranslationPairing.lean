import ExcitationUpperBound.Trial.Electron.ElectronWeylBounds
import ExcitationUpperBound.Pekar.LocalizedSquareRootFieldLimits

/-! Exact translation and square-root factorizations on the original
Bochner electron Hilbert space. The residual operator is arbitrary and
need not preserve any number graph. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Bosons
variable {I H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem electronTranslationL2_add (y z : Spatial.EuclideanSpace3)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronTranslationL2 y (electronTranslationL2 z F)=electronTranslationL2 (y+z) F := by
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [electronTranslationL2_ae y (electronTranslationL2 z F),
    electronTranslationL2_ae (y+z) F,hp.ae (electronTranslationL2_ae z F)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,add_assoc]

theorem electronTranslationL2_inner (y : Spatial.EuclideanSpace3)
    (F G : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪F,electronTranslationL2 y G⟫_ℂ=⟪electronTranslationL2 (-y) F,G⟫_ℂ := by
  have h := (electronTranslationL2 (-y)).inner_map_map F (electronTranslationL2 y G)
  rw [electronTranslationL2_add,neg_add_cancel,electronTranslationL2_zero] at h
  exact h.symm

theorem electronOperatorAmplification_map
    (b : HilbertBasis I ℂ H) (A : OnePhonon →L[ℂ] OnePhonon)
    (U : H →L[ℂ] H) (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronOperatorAmplification b A (U.compLpL 2 volume F)=
      U.compLpL 2 volume (electronOperatorAmplification b A F) := by
  exact DFunLike.congr_fun (electronOperatorAmplification_naturality b b A U) F

theorem electronOperatorAmplification_symmetric_pairing
    (b : HilbertBasis I ℂ H) (A : OnePhonon →L[ℂ] OnePhonon)
    (hA : A.IsSymmetric) (U : H →L[ℂ] H)
    (F G : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪F,U.compLpL 2 volume (electronOperatorAmplification b A G)⟫_ℂ=
      ⟪electronOperatorAmplification b A F,U.compLpL 2 volume G⟫_ℂ := by
  rw [electronOperatorAmplification_inner_adjoint,hA.clm_adjoint_eq,
    electronOperatorAmplification_map]

local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "R₀" => pekarReducedInverseL2 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

/-- The genuine translated correction kernel factors through two literal
square-root response vectors. The translation has the opposite sign on
the left electron vector. -/
theorem pekarTranslatedCorrection_pairing_squareRoot
    (b : HilbertBasis I ℂ H) (U : H →L[ℂ] H)
    (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3)
    (F G : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪F,U.compLpL 2 volume (electronTranslationL2 y
      (electronOperatorAmplification b
        (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (electronOperatorAmplification b R₀ G)))⟫_ℂ=
      ⟪electronOperatorAmplification b (pekarLocalizedSquareRootOperator R hR (-y)) F,
        U.compLpL 2 volume (electronOperatorAmplification b S G)⟫_ℂ := by
  have hS : (S).IsSymmetric := pekarReducedInverseSquareRoot_isPositive
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
    pekarHessianRealProfile pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos
    pekarHessianRealProfile_ae |>.isSymmetric
  have hC : (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).IsSymmetric := by
    intro f g
    exact spatialCutoffMultiplier_symmetric R hR f g
  rw [electronTranslationL2_map,electronTranslationL2_inner,
    electronOperatorAmplification_symmetric_pairing b _ hC,
    ← pekarReducedInverseSquareRoot_comp_self,electronOperatorAmplification_comp,
    ContinuousLinearMap.comp_apply,
    electronOperatorAmplification_symmetric_pairing b _ hS]
  rw [pekarLocalizedSquareRootOperator,electronOperatorAmplification_comp,
    electronOperatorAmplification_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,electronOperatorAmplification_positive_translation]

end Spatial.Analysis
