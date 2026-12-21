import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffTrialSelection

/-! The complete effective quadratic energy on the actual n+1-dimensional
finite squeezed trial spaces. The half-trace and occupation comparison are
both derived from the concrete Pekar cutoff response operator. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
open Spatial.Bosons
namespace PekarCutoffTrialSelection
variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

/-- The physical finite squeezed coefficient map. -/
def trialMap : (Fin (n+1) → ℂ) →ₗ[ℂ] PhononNumberFormGraph :=
  finiteSqueezedTrialMap a.basis a.weight a.weight_lt_one a.occupation

/-- The same vector in the original bosonic Fock carrier. -/
def physicalVector (c : Fin (n+1) → ℂ) : Spatial.Bosons.BosonicFockSpace :=
  numberDomainEmbedding (1/2) (by norm_num) (a.trialMap c)

theorem trialMap_injective : Function.Injective a.trialMap :=
  finiteSqueezedTrialMap_injective a.basis a.weight a.weight_lt_one a.occupation a.occupation_injective

theorem trialMap_finrank : Module.finrank ℂ (LinearMap.range a.trialMap)=n+1 :=
  finiteSqueezedTrialMap_finrank a.basis a.weight a.weight_lt_one a.occupation a.occupation_injective

theorem physicalVector_norm_sq (c : Fin (n+1) → ℂ) :
    ‖a.physicalVector c‖^2=∑ k, ‖c k‖^2 :=
  finiteSqueezedTrialMap_norm_sq a.basis a.weight a.weight_lt_one a.occupation a.occupation_injective c

theorem basis_derivative_orthogonal (i : Fin a.squeezedModes.card) (j : Fin 3) :
    ⟪a.basis (Sum.inl i),hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ=0 :=
  pekarSelectedCutoffBasis_derivative_orthogonal L a.squeezedModes a.positive i j

/-- Exact full-form control; the energy includes every unsqueezed mode. -/
theorem effective_energy_le (hε : 0≤ε) (c : Fin (n+1) → ℂ) :
    numberQuadraticEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L) (a.trialMap c)≤
      (pekarCutoffBogoliubovCorrection L+pekarOccupationLevel n+
        ε*(pekarTrialParticleBound n : ℝ)+η)*‖a.physicalVector c‖^2 := by
  let d := pekarSelectedCutoffFullWeight L a.squeezedModes
  have hd : ∀ i, 0≤d i := fun i => pekarCutoffResponseWeight_nonneg L _
  have hd1 : ∀ i, d i≤1 := fun i => pekarCutoffResponseWeight_le_one L _
  have hs : Summable d := (finiteModeSelectionEquiv a.squeezedModes).summable_iff.mpr
    (pekarCutoffResponseWeight_trace_bound L).1
  have h := finiteSqueezedTrialMap_full_energy_le a.basis d hd hd1 hs
    a.weight_lt_one a.occupation a.occupation_injective a.occupation_vacuum
    (a.occupation_energy_le hε) a.vacuumTail c
  have he : numberQuadraticEnergy a.basis d (a.trialMap c)=
      numberQuadraticEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L) (a.trialMap c) :=
    numberQuadraticEnergy_reindex (pekarCutoffComplexBasis L)
      (finiteModeSelectionEquiv a.squeezedModes) (pekarCutoffResponseWeight L)
      (pekarCutoffResponseWeight_nonneg L) (pekarCutoffResponseWeight_trace_bound L).1 (a.trialMap c)
  have ht : responseHalfTrace d=pekarCutoffBogoliubovCorrection L :=
    responseHalfTrace_reindex (finiteModeSelectionEquiv a.squeezedModes) (pekarCutoffResponseWeight L)
  change numberQuadraticEnergy a.basis d (a.trialMap c)≤
    (responseHalfTrace d+(pekarOccupationLevel n+ε*(pekarTrialParticleBound n : ℝ))+η)*
      ‖a.physicalVector c‖^2 at h
  rw [he,ht] at h
  exact h.trans_eq (by ring)

end PekarCutoffTrialSelection

/-- Concrete finite squeezed trial spaces attain the required effective
upper energy, uniformly in their additional vacuum squeezing dimension. -/
theorem pekarFiniteSqueezedTrial_effective_upper_bound (n : ℕ) :
    ∃ Cfrequency : ℝ, 0<Cfrequency ∧ ∃ Cenergy : ℝ, 0≤Cenergy ∧
      ∃ L₀ : ℝ, 1≤L₀ ∧ ∀ L : ℝ, L₀≤L → ∀ η : ℝ, 0<η →
      ∃ a : PekarCutoffTrialSelection n L (Cfrequency/Real.sqrt L) η,
      ∀ c : Fin (n+1) → ℂ,
        numberQuadraticEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L) (a.trialMap c)≤
          (pekarBogoliubovCorrection+3/2+pekarOccupationLevel n+Cenergy/Real.sqrt L+η)*
            ‖a.physicalVector c‖^2 := by
  obtain ⟨C,hC,L₀,hL₀,hselect⟩ := pekarCutoffTrialSelection_exists n
  obtain ⟨B,hB,htrace⟩ := pekarCutoffBogoliubovCorrection_upper_bound
  refine ⟨C,hC,B+C*(pekarTrialParticleBound n : ℝ),by positivity,L₀,hL₀,fun L hL η hη => ?_⟩
  obtain ⟨a⟩ := hselect L hL η hη
  refine ⟨a,fun c => ?_⟩
  have h := a.effective_energy_le (div_nonneg hC.le (Real.sqrt_nonneg L)) c
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hb := htrace L (hL₀.trans hL)
  calc
    _ ≤ (pekarBogoliubovCorrection+3/2+B/Real.sqrt L)+pekarOccupationLevel n+
        (C/Real.sqrt L)*(pekarTrialParticleBound n : ℝ)+η := by linarith
    _ = _ := by ring

end Spatial.Analysis
