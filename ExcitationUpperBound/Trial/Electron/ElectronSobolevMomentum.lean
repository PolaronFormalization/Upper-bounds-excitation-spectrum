import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplification
import ExcitationUpperBound.Trial.Electron.ElectronSobolevLocalization
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationRadialNorm

/-! The converse bridge from the actual vector weak H¹ graph to the
original self-adjoint electron momentum operators, with momentum -i∂. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "B" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)

theorem vectorCompactTest_toLp (φ : CompactSchwartzTest) (v : H) :
    (scalarSchwartzVector φ.val v).toLp 2 (volume : Measure Spatial.EuclideanSpace3) =
      residualElectronBasisLift v (CompactSchwartzTest.toLp 2 φ) := by
  rw [scalarSchwartzVector_toLp]
  rfl

theorem vectorCompactTest_momentum_toLp (φ : CompactSchwartzTest) (v : H) (j : Fin 3) :
    (schwartzMomentumDerivative j (scalarSchwartzVector φ.val v)).toLp 2
      (volume : Measure Spatial.EuclideanSpace3) =
        (-Complex.I) • residualElectronBasisLift v
          (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) := by
  apply Lp.ext
  filter_upwards [(schwartzMomentumDerivative j (scalarSchwartzVector φ.val v)).coeFn_toLp 2 volume,
    Lp.coeFn_smul (-Complex.I) (residualElectronBasisLift v
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ))),
    residualElectronBasisLift_ae v (CompactSchwartzTest.toLp 2
      (CompactSchwartzTest.coordinateDerivative j φ)),
    CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ)]
      with x hm hs hl hd
  rw [hm, hs, Pi.smul_apply, hl, hd, scalarSchwartzVector_momentum_apply,
    CompactSchwartzTest.coordinateDerivative_apply]
  exact mul_smul _ _ _

/-- Genuine weak derivatives give membership in the original momentum graph. -/
theorem residualElectronSobolev_momentum_graph (G : ResidualElectronSobolevSpace H)
    (j : Fin 3) :
    (G.val (SobolevMultiIndex.zero 1), (-Complex.I) • G.val (sobolevFirstIndex j)) ∈
      (momentumOperator (H := H) j).graph := by
  apply weakMomentumIdentity_implies_graph
  intro φ v
  let ψ := CompactSchwartzTest.ofSmoothScalarTest φ
  change ⟪(schwartzMomentumDerivative j (scalarSchwartzVector ψ.val v)).toLp 2 volume,
      G.val (SobolevMultiIndex.zero 1)⟫_ℂ =
    ⟪(scalarSchwartzVector ψ.val v).toLp 2 volume, (-Complex.I) • G.val (sobolevFirstIndex j)⟫_ℂ
  rw [vectorCompactTest_momentum_toLp, vectorCompactTest_toLp, inner_smul_left,
    inner_smul_right, residualElectronSobolev_first_identity]
  simp only [map_neg, Complex.conj_I, neg_neg]
  ring

theorem residualElectronSobolev_momentum_mem (G : ResidualElectronSobolevSpace H)
    (j : Fin 3) :
    G.val (SobolevMultiIndex.zero 1) ∈ (momentumOperator (H := H) j).domain := by
  obtain ⟨v, hv, _⟩ := (momentumOperator (H := H) j).mem_graph_iff.mp
    (residualElectronSobolev_momentum_graph G j)
  change (v : B) = G.val (SobolevMultiIndex.zero 1) at hv
  rw [← hv]
  exact v.property

theorem residualElectronSobolev_momentum_action (G : ResidualElectronSobolevSpace H)
    (j : Fin 3) :
    momentumOperator (H := H) j
      ⟨G.val (SobolevMultiIndex.zero 1), residualElectronSobolev_momentum_mem G j⟩ =
        (-Complex.I) • G.val (sobolevFirstIndex j) :=
  (momentumOperator (H := H) j).mem_graph_snd_inj
    ((momentumOperator (H := H) j).mem_graph _) (residualElectronSobolev_momentum_graph G j) rfl

/-- The same weak H¹ vector lies in the original radial momentum domain. -/
theorem residualElectronSobolev_absoluteMomentum_mem (G : ResidualElectronSobolevSpace H) :
    G.val (SobolevMultiIndex.zero 1) ∈ (absoluteMomentumPower (H := H) 1).domain :=
  smoothCoreFirst_domain_reverse _ (fun j => (-Complex.I) • G.val (sobolevFirstIndex j))
    (residualElectronSobolev_momentum_graph G)

theorem residualElectronSobolev_absoluteMomentum_norm_sq (G : ResidualElectronSobolevSpace H) :
    ‖absoluteMomentumPower (H := H) 1
      ⟨G.val (SobolevMultiIndex.zero 1), residualElectronSobolev_absoluteMomentum_mem G⟩‖ ^ 2 =
        ∑ j : Fin 3, ‖G.val (sobolevFirstIndex j)‖ ^ 2 := by
  have h := smoothCoreAbsoluteMomentum_norm_sq
    (G.val (SobolevMultiIndex.zero 1))
    (absoluteMomentumPower (H := H) 1
      ⟨G.val (SobolevMultiIndex.zero 1), residualElectronSobolev_absoluteMomentum_mem G⟩)
    (fun j => (-Complex.I) • G.val (sobolevFirstIndex j))
    ((absoluteMomentumPower (H := H) 1).mem_graph
      ⟨G.val (SobolevMultiIndex.zero 1), residualElectronSobolev_absoluteMomentum_mem G⟩)
    (residualElectronSobolev_momentum_graph G)
  simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using h

/-- Every amplified scalar H¹ lift has the original physical momentum domain. -/
theorem electronSobolevAmplification_momentum_graph {I : Type*}
    (b : HilbertBasis I ℂ H) (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (f : B) (j : Fin 3) :
    (electronOperatorAmplification b ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T) f,
      (-Complex.I) • electronOperatorAmplification b ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).comp T) f)
        ∈ (momentumOperator (H := H) j).graph :=
  residualElectronSobolev_momentum_graph (electronSobolevAmplification b T f) j

end Spatial.Analysis
