import StrongCoupling.Spatial.Occupation.OccupationActions
import StrongCoupling.Spatial.Fock.NumberConjugation
noncomputable section
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

private def numberCutoffFormLinear (N : ℕ) : Spatial.Bosons.BosonicFockSpace →ₗ[ℂ] PhononNumberFormGraph where
  toFun u := show PhononNumberFormGraph from
    (⟨cutoff Spatial.Bosons.Sector N u,Spatial.Bosons.scalarDiagonal_cutoff_mem Spatial.Bosons.Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) N u⟩ :
      (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)).domain)
  map_add' u v := Subtype.ext ((cutoff Spatial.Bosons.Sector N).map_add u v)
  map_smul' c u := Subtype.ext ((cutoff Spatial.Bosons.Sector N).map_smul c u)

private theorem numberCutoffFormLinear_bound (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖numberCutoffFormLinear N u‖ ≤ Real.sqrt (N+1 : ℕ)*‖u‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  change ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)
    ⟨cutoff Spatial.Bosons.Sector N u,Spatial.Bosons.scalarDiagonal_cutoff_mem Spatial.Bosons.Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) N u⟩‖ ≤ _
  have h : ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)
      ⟨cutoff Spatial.Bosons.Sector N u,Spatial.Bosons.scalarDiagonal_cutoff_mem Spatial.Bosons.Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) N u⟩‖ ≤
      ‖(Real.sqrt (N+1 : ℕ):ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro n
    rw [Spatial.Bosons.shiftedNumberPower_apply]
    change ‖((((n:ℝ)+1)^(1/2:ℝ):ℝ):ℂ) • cutoff Spatial.Bosons.Sector N u n‖ ≤ ‖(Real.sqrt (N+1 : ℕ):ℂ) • u n‖
    rw [cutoff_apply]
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn]
      simp only [norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (1/2:ℝ)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (u n))
      rw [←Real.sqrt_eq_rpow,Nat.cast_add,Nat.cast_one]
      have hn' : (n:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hn
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [ite_eq_right hn,smul_zero,norm_zero]
      exact norm_nonneg _
  simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

def numberCutoffFormLift (N : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] PhononNumberFormGraph :=
  (numberCutoffFormLinear N).mkContinuous (Real.sqrt (N+1 : ℕ)) (numberCutoffFormLinear_bound N)

theorem numberCutoffFormLift_embedding (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    numberDomainEmbedding (1/2) (by norm_num) (numberCutoffFormLift N u)=cutoff Spatial.Bosons.Sector N u := by
  rw [numberDomainEmbedding_apply]
  rfl

theorem numberCutoffFormLift_bound (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖numberCutoffFormLift N u‖ ≤ Real.sqrt (N+1 : ℕ)*‖u‖ := numberCutoffFormLinear_bound N u

theorem numberCutoffFormLift_of_cutoff (N : ℕ) (u : PhononNumberFormGraph)
    (hcut : cutoff Spatial.Bosons.Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    numberCutoffFormLift N (numberDomainEmbedding (1/2) (by norm_num) u)=u := by
  apply Subtype.ext
  change cutoff Spatial.Bosons.Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=u.val
  exact hcut.trans (numberDomainEmbedding_apply (1/2) (by norm_num) u)

end Spatial.Analysis
