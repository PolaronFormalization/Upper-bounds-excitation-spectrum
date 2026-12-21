import StrongCoupling.Spatial.Coordinates.Comparison

/-!
# Spatial coordinates at arbitrary total momentum

The form domain in Fourier coordinates is independent of the fiber momentum.
Transport the shifted momentum by the maximal graph identity. The number
action and the interaction are unchanged on a fixed physical vector.
-/

noncomputable section

set_option autoImplicit false

open Spatial.Bosons Froehlich.Fiber StrongCoupling.Hamiltonian

namespace Spatial.Coordinates

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson) (P : Fock.Momentum)

/-- The spatial form domain carries the ambient Fock norm at every momentum. -/
def domainFourierAt : (jointMomentumNumber b).domain ≃ₗᵢ[ℂ] energyDomain P where
  toFun u := ⟨Fock.fourier u.val, by
    rw [energyDomain_eq P 0]
    exact (joint_domain_iff b u.val).mp u.property⟩
  invFun v := ⟨Fock.fourier.symm v.val, (joint_domain_iff b _).mpr (by
    rw [LinearIsometryEquiv.apply_symm_apply, energyDomain_eq 0 P]
    exact v.property)⟩
  left_inv u := Subtype.ext (Fock.fourier.symm_apply_apply u.val)
  right_inv v := Subtype.ext (Fock.fourier.apply_symm_apply v.val)
  map_add' u v := Subtype.ext (map_add Fock.fourier u.val v.val)
  map_smul' c u := Subtype.ext (map_smul Fock.fourier c u.val)
  norm_map' u := Fock.fourier.norm_map u.val

/-- The spatial singular interaction is independent of the momentum label.
For the same physical vector, all finite-cutoff field pairings coincide. -/
theorem interaction_diagonal_eq_of_embedding_eq (w : EnergySpace 0) (v : EnergySpace P)
    (h : energyEmbedding 0 w = energyEmbedding P v) :
    (Froehlich.Signed.Fiber.interaction fourierConstant 0).diagonal w =
      (Froehlich.Signed.Fiber.interaction fourierConstant P).diagonal v := by
  have he : positionInput 0 w = positionInput P v := by
    apply Subtype.ext
    rw [positionInput_val, positionInput_val, h]
  have ht := positionCutoff_pairing_tendsto 0 w w
  rw [he] at ht
  exact congrArg Complex.re (tendsto_nhds_unique ht (positionCutoff_pairing_tendsto P v v))

variable (u : (jointMomentumNumber b).domain) (v : EnergySpace P)
  (hv : Fock.fourier u.val = energyEmbedding P v)

include hv

/-- The shifted spatial action is exactly the library kinetic coordinate. -/
theorem fourier_shifted_momentum (j : Fin 3) :
    Fock.fourier (jointMomentumNumber b u (.inl j) - (P j : ℂ) • u.val) =
      kinetic P j v := by
  have h : (u.val, jointMomentumNumber b u (.inl j)) ∈ (phononMomentum b j).graph :=
    (phononMomentum b j).mem_graph
      ⟨u.val, (Submodule.mem_iInf _).mp (jointMomentumNumber_domain b u.val |>.mp u.property).1 j⟩
  have hg := (momentum_graph_iff b j _ _).mp h
  have hk := (Fock.momentum j).mem_graph_snd_inj hg (kinetic_momentum_graph P j v) hv
  have hs : Fock.fourier ((P j : ℂ) • u.val) = (P j : ℂ) • energyEmbedding P v :=
    (map_smul Fock.fourier (P j : ℂ) u.val).trans
      (congrArg (fun z : Fock.Space => (P j : ℂ) • z) hv)
  exact (map_sub Fock.fourier (jointMomentumNumber b u (.inl j))
    ((P j : ℂ) • u.val)).trans
      ((congrArg₂ (· - ·) hk hs).trans (add_sub_cancel_right _ _))

/-- Comparison of the unscaled number action at fixed total momentum. -/
theorem fourier_number_half :
    Fock.fourier (jointMomentumNumber b u (.inr ())) = numberAction P v := by
  obtain ⟨w, hw⟩ := (joint_domain_iff b u.val).mp u.property
  have he : energyEmbedding 0 w = Fock.fourier u.val := hw
  rw [number_eq b u w he.symm]
  apply lp.ext
  funext n
  rw [numberAction_apply, numberAction_apply, he, hv]

local notation "cv" => Spatial.Analysis.dilationAmplitude (2 * Real.pi)
local notation "S" => weightedFiberSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
  unitConfigurationWeight_permutation b unitConfigurationWeight_covariance

/-- Comparison of the interaction, with its strong-coupling coefficient. -/
theorem interaction_eq_at_momentum (α : ℝ) (hα : 1 ≤ α) :
    2 * (S α hα cv (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα u)).re =
      α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant P).diagonal v := by
  obtain ⟨w, hw⟩ := (joint_domain_iff b u.val).mp u.property
  have he : energyEmbedding 0 w = Fock.fourier u.val := hw
  rw [← interaction_diagonal_eq_of_embedding_eq P w v (he.trans hv)]
  exact interaction_eq b α hα u w he.symm

end Spatial.Coordinates
