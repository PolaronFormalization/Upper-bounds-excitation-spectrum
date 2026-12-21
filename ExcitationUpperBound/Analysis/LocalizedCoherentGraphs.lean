import ExcitationUpperBound.Trial.Electron.ElectronLocalizationGraphContinuity

/-! The actual localized, inverse-frame finite-mode coefficients as continuous
physical electron H¹ graphs, and their jointly measurable coherent sections. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

/-- A fixed bounded residual map acts on all four physical graph components. -/
def residualElectronSobolevMap (T : R →L[ℂ] S) (G : ResidualElectronSobolevSpace R) :
    ResidualElectronSobolevSpace S :=
  ⟨WithLp.toLp 2 (fun β => T.compLpL 2 volume (G.val β)),
    (mem_residualElectronSobolevGraph _).mpr
      (residualElectronWeakGraph_map T (fun β => G.val β)
        ((mem_residualElectronSobolevGraph G.val).mp G.property))⟩

theorem continuous_residualElectronSobolevMap (T : R →L[ℂ] S) :
    Continuous (residualElectronSobolevMap T) := by
  have hc : Continuous (fun G : ResidualElectronSobolevSpace R => WithLp.toLp 2
      (fun β : SobolevMultiIndex 1 => T.compLpL 2 volume (G.val β))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun β =>
      (T.compLpL 2 volume).continuous.comp (residualElectronComponentCLM β).continuous))
  exact hc.subtype_mk _

private theorem continuous_isometry_family_varying {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Spatial.EuclideanSpace3 → E →ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u))
    (U : Spatial.EuclideanSpace3 → E) (hU : Continuous U) :
    Continuous (fun y => T y (U y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousAt_iff.mp (hU.continuousAt (x := y₀)) (ε/2) (by linarith)
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuousAt_iff.mp ((hT (U y₀)).continuousAt (x := y₀)) (ε/2) (by linarith)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun y hy => ?_⟩
  have hi := h₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have ht := h₂ (lt_of_lt_of_le hy (min_le_right _ _))
  calc
    _ ≤ dist (T y (U y)) (T y (U y₀)) + dist (T y (U y₀)) (T y₀ (U y₀)) := dist_triangle _ _ _
    _ = dist (U y) (U y₀) + dist (T y (U y₀)) (T y₀ (U y₀)) := by rw [(T y).dist_map]
    _ < ε := by linarith

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

def localizedElectronSobolevGraph (L : ℝ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    Spatial.EuclideanSpace3 → ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace :=
  Classical.choose (exists_continuous_localized_electronGraph L G)

theorem continuous_localizedElectronSobolevGraph (L : ℝ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    Continuous (localizedElectronSobolevGraph L G) :=
  (Classical.choose_spec (exists_continuous_localized_electronGraph L G)).1

theorem localizedElectronSobolevGraph_zero (L : ℝ)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    (localizedElectronSobolevGraph L G y).val (SobolevMultiIndex.zero 1) =
      electronLocalization L y (G.val (SobolevMultiIndex.zero 1)) :=
  ((Classical.choose_spec (exists_continuous_localized_electronGraph L G)).2 y).1

/-- The Fourier-side Γ(τ_y)*Ψ_y, acting on the original value and all electron derivatives. -/
def inverseFrameLocalizedElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace :=
  residualElectronSobolevFrame (secondQuantization b (oneBosonModulation y)).symm
    (localizedElectronSobolevGraph L G y)

theorem continuous_inverseFrameLocalizedElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    Continuous (inverseFrameLocalizedElectronGraph b L G) :=
  continuous_isometry_family_varying
    (fun y => residualElectronSobolevFrame (secondQuantization b (oneBosonModulation y)).symm)
    (continuous_coherentInverseFrame_electronGraph b) _ (continuous_localizedElectronSobolevGraph L G)

/-- The literal finite-mode coefficient U_(y,p), in the actual residual H¹ graph. -/
def localizedFiniteModeElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (y : Spatial.EuclideanSpace3) (p : Fin d → ℕ) :
    ResidualElectronSobolevSpace (complementOccupationFock b) :=
  residualElectronSobolevMap (finiteModeElectronCoefficientCLM b p) (inverseFrameLocalizedElectronGraph b L G y)

theorem continuous_localizedFiniteModeElectronGraph (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L : ℝ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) (p : Fin d → ℕ) :
    Continuous (fun y => localizedFiniteModeElectronGraph b L G y p) :=
  (continuous_residualElectronSobolevMap (finiteModeElectronCoefficientCLM b p)).comp
    (continuous_inverseFrameLocalizedElectronGraph b L G)

/-- The finite coherent formula from the hard-number occupation set. -/
def finiteLocalizedCoherentGraphSection (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (N : ℕ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) :
    ResidualElectronSobolevSpace (complementOccupationFock b) :=
  finiteCoherentExpansion (finiteModeHardOccupations d N)
    (localizedFiniteModeElectronGraph b L G p.1) (α • p.2)

theorem continuous_finiteLocalizedCoherentGraphSection (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (N : ℕ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    Continuous (finiteLocalizedCoherentGraphSection b L α N G) :=
  continuous_finiteCoherentPhysicalGraph α _ _ (continuous_localizedFiniteModeElectronGraph b L G)

theorem stronglyMeasurable_finiteLocalizedCoherentGraphSection (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (L α : ℝ) (N : ℕ) (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    StronglyMeasurable (finiteLocalizedCoherentGraphSection b L α N G) :=
  stronglyMeasurable_finiteCoherentPhysicalGraph α _ _ (continuous_localizedFiniteModeElectronGraph b L G)

end Spatial.Analysis
