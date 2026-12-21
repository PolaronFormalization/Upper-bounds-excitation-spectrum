import ExcitationUpperBound.Analysis.Coherent.CoherentSobolevSections
import StrongCoupling.Spatial.Coherent.FiniteModeHardSupport
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual finite-mode coefficients preserve the physical electron weak graph.
The adjoint test identity is the source's pairing of vector derivatives. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

private theorem residualElectronBasisLift_pairing_compLp (T : R →L[ℂ] S) (r : S)
    (φ : Spatial.OnePhonon) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪residualElectronBasisLift r φ,T.compLpL 2 volume U⟫_ℂ =
      ⟪residualElectronBasisLift (T.adjoint r) φ,U⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae r φ,T.coeFn_compLpL U,
    residualElectronBasisLift_ae (T.adjoint r) φ] with x hr hT ha
  rw [hr,hT,ha,inner_smul_left,inner_smul_left,T.adjoint_inner_left]

/-- A bounded residual operator acts on the value and the three derivatives,
with no additional regularity hypothesis. -/
theorem residualElectronWeakGraph_map (T : R →L[ℂ] S)
    (G : SobolevMultiIndex 1 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) :
    ResidualElectronWeakGraph (fun β => T.compLpL 2 volume (G β)) := by
  intro β φ r
  simp_rw [residualElectronBasisLift_pairing_compLp]
  exact hG β φ (T.adjoint r)

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The actual coefficient of the original finite-mode Fock splitting. -/
def finiteModeElectronCoefficientCLM (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (p : Fin d → ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] complementOccupationFock b :=
  (lp.evalCLM ℂ (fun _ : Fin d → ℕ => complementOccupationFock b) 2 p).comp
    (finiteModeFockFactorization b).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem finiteModeElectronCoefficientCLM_apply
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (p : Fin d → ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    finiteModeElectronCoefficientCLM b p u = finiteModeFockFactorization b u p := rfl

/-- Every physical finite-mode coefficient has the electron weak derivatives
obtained from the original vector graph components. -/
theorem finiteModeElectronCoefficient_weakGraph
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (p : Fin d → ℕ)
    (G : SobolevMultiIndex 1 → Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) :
    ResidualElectronWeakGraph
      (fun β => (finiteModeElectronCoefficientCLM b p).compLpL 2 volume (G β)) :=
  residualElectronWeakGraph_map (finiteModeElectronCoefficientCLM b p) G hG

/-- The residual coordinate basis is the existing complementary occupation unitary. -/
def complementElectronHilbertBasis (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) :
    HilbertBasis (J →₀ ℕ) ℂ (complementOccupationFock b) :=
  HilbertBasis.ofRepr (complementOccupationCoordinates b)

/-- Each actual finite-mode electron coefficient admits the source's scalar H¹
coordinates. Their existence is proved, not made a premise of later estimates. -/
theorem finiteModeElectronCoefficient_exists_sobolevCoordinates
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson) (p : Fin d → ℕ)
    (G : SobolevMultiIndex 1 → Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : ResidualElectronWeakGraph G) :
    ∃ u : lp (fun _ : J →₀ ℕ => SobolevWeakSpace 1) 2, ∀ β,
      pekarResidualGraphComponent (complementElectronHilbertBasis b).orthonormal u β =
        (finiteModeElectronCoefficientCLM b p).compLpL 2 volume (G β) :=
  (residualElectronWeakGraph_iff_coordinates (complementElectronHilbertBasis b) _).mp
    (finiteModeElectronCoefficient_weakGraph b p G hG)

/-- Only the four physical L² components of the vector electron graph. -/
abbrev ResidualElectronSobolevAmbient (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :=
  PiLp 2 (fun _ : SobolevMultiIndex 1 => Lp H 2 (volume : Measure Spatial.EuclideanSpace3))

def residualElectronSobolevFunctional (β : SobolevMultiIndex 1) (φ : CompactSchwartzTest) (r : R) :
    ResidualElectronSobolevAmbient R →L[ℂ] ℂ :=
  (innerSL ℂ (residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ))).comp
      (PiLp.proj 2 (fun _ : SobolevMultiIndex 1 => Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) β) -
    ((-1:ℂ)^β.degree) •
      (innerSL ℂ (residualElectronBasisLift r (CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ)))).comp
        (PiLp.proj 2 (fun _ : SobolevMultiIndex 1 => Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
          (SobolevMultiIndex.zero 1))

def residualElectronSobolevGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Submodule ℂ (ResidualElectronSobolevAmbient H) :=
  ⨅ β : SobolevMultiIndex 1, ⨅ φ : CompactSchwartzTest, ⨅ r : H,
    (residualElectronSobolevFunctional β φ r).ker

/-- Membership is precisely the already verified distributional weak identity. -/
theorem mem_residualElectronSobolevGraph (G : ResidualElectronSobolevAmbient R) :
    G ∈ residualElectronSobolevGraph R ↔ ResidualElectronWeakGraph (fun β => G β) := by
  simp [residualElectronSobolevGraph,residualElectronSobolevFunctional,
    ResidualElectronWeakGraph,sub_eq_zero]

theorem isClosed_residualElectronSobolevGraph :
    IsClosed (residualElectronSobolevGraph R : Set (ResidualElectronSobolevAmbient R)) := by
  simp only [residualElectronSobolevGraph,Submodule.coe_iInf]
  exact isClosed_iInter (fun β => isClosed_iInter (fun φ => isClosed_iInter (fun r =>
    (residualElectronSobolevFunctional β φ r).isClosed_ker)))

/-- The actual complete vector H¹ graph; the residual Hilbert carrier is unchanged. -/
abbrev ResidualElectronSobolevSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] := residualElectronSobolevGraph H

instance : CompleteSpace (ResidualElectronSobolevSpace R) :=
  isClosed_residualElectronSobolevGraph.completeSpace_coe

def residualElectronComponentCLM (β : SobolevMultiIndex 1) :
    ResidualElectronSobolevSpace R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (PiLp.proj 2 (fun _ : SobolevMultiIndex 1 => Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) β).comp
    (residualElectronSobolevGraph R).subtypeL

theorem residualElectronSobolevSpace_norm_sq (G : ResidualElectronSobolevSpace R) :
    ‖G‖^2 = ∑ β : SobolevMultiIndex 1, ‖G.val β‖^2 := PiLp.norm_sq_eq_of_L2 _ G.val

/-- The finite source formula is jointly continuous into the actual complete
physical H¹ graph, with the four-component graph norm. -/
theorem continuous_finiteCoherentPhysicalGraph {m : ℕ} (α : ℝ) (F : Finset (Fin m → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin m → ℕ) → ResidualElectronSobolevSpace R)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    Continuous (fun p : Spatial.EuclideanSpace3 × (Fin m → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) :=
  continuous_finiteCoherentExpansion_parameters α F U hU

theorem stronglyMeasurable_finiteCoherentPhysicalGraph {m : ℕ} (α : ℝ) (F : Finset (Fin m → ℕ))
    (U : Spatial.EuclideanSpace3 → (Fin m → ℕ) → ResidualElectronSobolevSpace R)
    (hU : ∀ h, Continuous (fun y => U y h)) :
    StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × (Fin m → ℂ) =>
      finiteCoherentExpansion F (U p.1) (α • p.2)) := by
  letI : SecondCountableTopologyEither (Spatial.EuclideanSpace3 × (Fin m → ℂ))
      (ResidualElectronSobolevSpace R) := ⟨Or.inl inferInstance⟩
  exact (continuous_finiteCoherentPhysicalGraph α F U hU).stronglyMeasurable

end Spatial.Analysis
