import ExcitationUpperBound.Analysis.LocalizedCoherentGraphs
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationNumberSupport

/-! Identification of finite graph-valued coherent sections with the original
coherent evaluation on hard-cutoff physical states. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Bosons
variable {J : Type*}

/-- The original sector cutoff commutes with every induced one-particle unitary. -/
theorem secondQuantization_cutoff (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    secondQuantization b U (cutoff Spatial.Bosons.Sector N u) = cutoff Spatial.Bosons.Sector N (secondQuantization b U u) := by
  apply lp.ext
  funext n
  simp only [secondQuantization_sector,cutoff_apply]
  split_ifs <;> simp only [map_zero]

theorem secondQuantization_inverse_cutoff (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    (secondQuantization b U).symm (cutoff Spatial.Bosons.Sector N u) =
      cutoff Spatial.Bosons.Sector N ((secondQuantization b U).symm u) := by
  simpa only [secondQuantization_symm] using secondQuantization_cutoff b U.symm N u

end Spatial.Bosons
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The original coherent evaluation as the bounded linear operator it defines. -/
def coherentOccupationEvaluationCLM {d : ℕ} (w : Fin d → ℂ) :
    lp (fun _ : Fin d → ℕ => E) 2 →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := coherentOccupationEvaluation w
      map_add' := fun u v => by
        simp only [coherentOccupationEvaluation,lp.coeFn_add,Pi.add_apply,smul_add]
        exact (coherentOccupationEvaluation_summable w u).tsum_add (coherentOccupationEvaluation_summable w v)
      map_smul' := fun c u => by
        change (∑' h, finiteGaussianOccupationAmplitude h w • (c • u h)) =
          c • (∑' h, finiteGaussianOccupationAmplitude h w • u h)
        have hf : (fun h => finiteGaussianOccupationAmplitude h w • (c • u h)) =
            (fun h => c • (finiteGaussianOccupationAmplitude h w • u h)) := by
          funext h
          exact smul_comm _ _ _
        rw [hf]
        exact (coherentOccupationEvaluation_summable w u).tsum_const_smul c }
    1 (fun u => by
      change ‖coherentOccupationEvaluation w u‖ ≤ 1*‖u‖
      simpa only [one_mul] using coherentOccupationEvaluation_norm_le w u)

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

def finiteModeCoherentEvaluationCLM (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (α : ℝ)
    (z : Fin d → ℂ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] complementOccupationFock b :=
  (coherentOccupationEvaluationCLM (α • z)).comp
    (finiteModeFockFactorization b).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem finiteModeCoherentEvaluationCLM_apply
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (α : ℝ) (z : Fin d → ℂ) (u : Spatial.Bosons.BosonicFockSpace) :
    finiteModeCoherentEvaluationCLM b α z u = finiteModeCoherentEvaluation b α u z := rfl

/-- The original localized and inverse-frame electron state, with no truncation
of the coherent evaluation or substitution of its residual carrier. -/
def inverseFrameLocalizedElectronState (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L : ℝ) (u : Spatial.Bosons.ElectronPhononSpace) (y : Spatial.EuclideanSpace3) : Spatial.Bosons.ElectronPhononSpace :=
  (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume (electronLocalization L y u)

def originalLocalizedCoherentSection (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (u : Spatial.Bosons.ElectronPhononSpace) (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    Lp (complementOccupationFock b) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume (inverseFrameLocalizedElectronState b L u y)

/-- Localization and the exact inverse coherent frame retain the original cutoff. -/
theorem inverseFrameLocalizedElectronState_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ) (N : ℕ)
    (u : Spatial.Bosons.ElectronPhononSpace) (hu : (cutoff Spatial.Bosons.Sector N).compLp u = u) (y : Spatial.EuclideanSpace3) :
    (cutoff Spatial.Bosons.Sector N).compLpL 2 volume (inverseFrameLocalizedElectronState b L u y) =
      inverseFrameLocalizedElectronState b L u y := by
  let V := electronLocalization L y u
  let A := (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hV : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume V = V :=
    electronLocalization_numberSupport L y N u hu
  have hrep := (cutoff Spatial.Bosons.Sector N).coeFn_compLpL V
  change (cutoff Spatial.Bosons.Sector N).compLpL 2 volume V =ᵐ[volume] (fun x => cutoff Spatial.Bosons.Sector N (V x)) at hrep
  rw [hV] at hrep
  change (cutoff Spatial.Bosons.Sector N).compLpL 2 volume (A.compLpL 2 volume V) = A.compLpL 2 volume V
  apply Lp.ext
  filter_upwards [(cutoff Spatial.Bosons.Sector N).coeFn_compLpL (A.compLpL 2 volume V),
    A.coeFn_compLpL V,hrep] with x ho ha hv
  rw [ho,ha]
  change cutoff Spatial.Bosons.Sector N ((secondQuantization b (oneBosonModulation y)).symm (V x)) =
    (secondQuantization b (oneBosonModulation y)).symm (V x)
  rw [← secondQuantization_inverse_cutoff b (oneBosonModulation y) N]
  rw [← hv]

/-- Existing finite-sum representative lemmas give the literal polynomial AE. -/
theorem finiteCoherentExpansion_Lp_ae {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {m : ℕ} (F : Finset (Fin m → ℕ))
    (v : (Fin m → ℕ) → Lp S 2 (volume : Measure Spatial.EuclideanSpace3)) (w : Fin m → ℂ) :
    finiteCoherentExpansion F v w =ᵐ[volume]
      (fun x => finiteCoherentExpansion F (fun h => v h x) w) := by
  have hs := (Lp.coeFn_finsetSum F (fun h => finiteGaussianOccupationAmplitude h w • v h)).trans
    (eventuallyEq_sum (fun h _ => Lp.coeFn_smul (finiteGaussianOccupationAmplitude h w) (v h)))
  unfold finiteCoherentExpansion
  filter_upwards [hs] with x hx
  simpa only [Finset.sum_apply,Pi.smul_apply] using hx

/-- The coherent L² class of a physical cutoff state is its finite polynomial,
with no truncation error or conditional domain assertion. -/
theorem finiteModeCoherentEvaluation_electron_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (N : ℕ) (α : ℝ) (z : Fin d → ℂ)
    (Y : Spatial.Bosons.ElectronPhononSpace) (hY : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y = Y) :
    (finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y =
      finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun h => (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y) (α • z) := by
  have hcut := (cutoff Spatial.Bosons.Sector N).coeFn_compLpL Y
  change (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y =ᵐ[volume] (fun x => cutoff Spatial.Bosons.Sector N (Y x)) at hcut
  rw [hY] at hcut
  have hc : ∀ᵐ x ∂volume, ∀ h : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) h :=
    ae_all_iff.mpr (fun h => (finiteModeElectronCoefficientCLM b h).coeFn_compLpL Y)
  apply Lp.ext
  filter_upwards [(finiteModeCoherentEvaluationCLM b α z).coeFn_compLpL Y,
    finiteCoherentExpansion_Lp_ae (finiteModeHardOccupations d N)
      (fun h => (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y) (α • z),hc,hcut] with x ho hf hx hs
  rw [ho,hf,finiteModeCoherentEvaluationCLM_apply,
    finiteModeCoherentEvaluation_eq_finite_of_cutoff b N (Y x) hs.symm α z]
  unfold finiteCoherentExpansion
  apply Finset.sum_congr rfl
  intro h _
  change finiteGaussianOccupationAmplitude h (α • z) • finiteModeFockFactorization b (Y x) h =
    finiteGaussianOccupationAmplitude h (α • z) • ((finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x)
  rw [hx h]

/-- The graph's value is literally the original localized inverse-frame state. -/
theorem inverseFrameLocalizedElectronGraph_zero
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    (inverseFrameLocalizedElectronGraph b L G y).val (SobolevMultiIndex.zero 1) =
      inverseFrameLocalizedElectronState b L (G.val (SobolevMultiIndex.zero 1)) y := by
  change (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume ((localizedElectronSobolevGraph L G y).val (SobolevMultiIndex.zero 1)) = _
  rw [localizedElectronSobolevGraph_zero]
  rfl

/-- Identification needed before any downstream Gaussian/Fubini application. -/
theorem finiteLocalizedCoherentGraphSection_zero_eq_original
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLp (G.val (SobolevMultiIndex.zero 1)) = G.val (SobolevMultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    (finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (SobolevMultiIndex.zero 1) =
      originalLocalizedCoherentSection b L α (G.val (SobolevMultiIndex.zero 1)) y z := by
  rw [originalLocalizedCoherentSection,finiteModeCoherentEvaluation_electron_eq_finite b N α z _
    (inverseFrameLocalizedElectronState_cutoff b L N _ hG y)]
  change residualElectronComponentCLM (SobolevMultiIndex.zero 1)
      (finiteCoherentExpansion (finiteModeHardOccupations d N) (localizedFiniteModeElectronGraph b L G y) (α • z)) = _
  simp only [finiteCoherentExpansion,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro h _
  change finiteGaussianOccupationAmplitude h (α • z) •
      (finiteModeElectronCoefficientCLM b h).compLpL 2 volume
        ((inverseFrameLocalizedElectronGraph b L G y).val (SobolevMultiIndex.zero 1)) = _
  rw [inverseFrameLocalizedElectronGraph_zero]

end Spatial.Analysis
