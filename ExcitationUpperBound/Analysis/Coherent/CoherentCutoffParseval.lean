import ExcitationUpperBound.Analysis.Coherent.CoherentCutoffSections

/-! Finite-cutoff Parseval in the actual physical electron graph. Weak-derivative
uniqueness propagates its zeroth cutoff support to all three derivatives. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

theorem residualElectronSobolev_zero_of_zeroth_zero (b : HilbertBasis I ℂ R)
    (G : ResidualElectronSobolevSpace R) (h0 : G.val (SobolevMultiIndex.zero 1) = 0) : G = 0 := by
  obtain ⟨u,hu⟩ := (residualElectronWeakGraph_iff_coordinates b (fun β => G.val β)).mp
    ((mem_residualElectronSobolevGraph G.val).mp G.property)
  have hzero (i : I) : (u i).val (SobolevMultiIndex.zero 1) = 0 := by
    have h := residualElectronBasisCoefficient_coordinateIsometry b
      (pekarResidualSobolevCoordinates u (SobolevMultiIndex.zero 1)) i
    change residualElectronBasisCoefficient (b i)
      (pekarResidualGraphComponent b.orthonormal u (SobolevMultiIndex.zero 1)) =
        (u i).val (SobolevMultiIndex.zero 1) at h
    rw [hu (SobolevMultiIndex.zero 1),h0,map_zero] at h
    exact h.symm
  have huz : u = 0 := by
    apply lp.ext
    funext i
    exact sobolevWeakSpace_zero_of_zeroth_zero (u i) (hzero i)
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  change G.val β = 0
  rw [← hu β,huz]
  change residualElectronCoordinateIsometry b.orthonormal (pekarResidualSobolevCoordinates 0 β) = 0
  have hc : pekarResidualSobolevCoordinates (0 : lp (fun _ : I => SobolevWeakSpace 1) 2) β = 0 := by
    apply lp.ext
    funext i
    rfl
  rw [hc,map_zero]

theorem residualElectronSobolev_zeroth_injective (b : HilbertBasis I ℂ R) :
    Function.Injective (fun G : ResidualElectronSobolevSpace R => G.val (SobolevMultiIndex.zero 1)) := by
  intro G H h
  apply sub_eq_zero.mp
  apply residualElectronSobolev_zero_of_zeroth_zero b (G-H)
  change G.val (SobolevMultiIndex.zero 1)-H.val (SobolevMultiIndex.zero 1)=0
  exact sub_eq_zero.mpr h

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- A physical cutoff on the electron vector holds on all weak derivatives. -/
theorem residualElectronSobolev_cutoff_components (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (N : ℕ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume (G.val (SobolevMultiIndex.zero 1)) =
      G.val (SobolevMultiIndex.zero 1)) (β : SobolevMultiIndex 1) :
    (cutoff Spatial.Bosons.Sector N).compLpL 2 volume (G.val β) = G.val β := by
  have he : residualElectronSobolevMap (cutoff Spatial.Bosons.Sector N) G = G := by
    apply residualElectronSobolev_zeroth_injective (occupationFockHilbertBasis b)
    exact hG
  exact congrArg (fun H : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace => H.val β) he

theorem finiteModeFockFactorization_cutoff_norm_sq (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) (hu : cutoff Spatial.Bosons.Sector N u = u) :
    (∑ h ∈ finiteModeHardOccupations d N, ‖finiteModeFockFactorization b u h‖^2) = ‖u‖^2 := by
  have hn := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (finiteModeFockFactorization b u)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] at hn
  rw [hn]
  symm
  apply tsum_eq_sum
  intro h hh
  rw [finiteModeFockFactorization_eq_zero_of_cutoff b N u hu h hh,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

/-- Finite Parseval after electron integration uses only the original
factorization and its genuine hard-number support. -/
theorem finiteModeElectronCoefficient_cutoff_norm_sq (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (N : ℕ) (Y : Spatial.Bosons.ElectronPhononSpace) (hY : (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y = Y) :
    (∑ h ∈ finiteModeHardOccupations d N,
      ‖(finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y‖^2) = ‖Y‖^2 := by
  have hi (h : Fin d → ℕ) : Integrable (fun x =>
      ‖(finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hc : ∀ᵐ x ∂volume, ∀ h : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b h).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) h :=
    ae_all_iff.mpr (fun h => (finiteModeElectronCoefficientCLM b h).coeFn_compLpL Y)
  have hs := (cutoff Spatial.Bosons.Sector N).coeFn_compLpL Y
  change (cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y =ᵐ[volume] (fun x => cutoff Spatial.Bosons.Sector N (Y x)) at hs
  rw [hY] at hs
  simp_rw [l2_norm_sq (𝕜 := ℂ)]
  rw [← integral_finsetSum _ (fun h _ => hi h)]
  apply integral_congr_ae
  filter_upwards [hc,hs] with x hx hcut
  simp_rw [hx]
  exact finiteModeFockFactorization_cutoff_norm_sq b N (Y x) hcut.symm

/-- The inverse frame preserves each physical derivative's L² norm. -/
theorem inverseFrameLocalizedElectronGraph_component_norm
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (L : ℝ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3)
    (β : SobolevMultiIndex 1) :
    ‖(inverseFrameLocalizedElectronGraph b L G y).val β‖ = ‖(localizedElectronSobolevGraph L G y).val β‖ :=
  electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _

end Spatial.Analysis
