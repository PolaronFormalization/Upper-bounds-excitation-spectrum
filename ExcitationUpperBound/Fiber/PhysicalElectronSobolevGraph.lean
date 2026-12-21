import ExcitationUpperBound.Analysis.Coherent.CoherentElectronFrameContinuity
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationMomentumDomination
import StrongCoupling.Spatial.Analysis.WeakDerivatives

/-! The physical momentum domains imply the vector weak H¹ graph used in
coherent conditioning. The momentum is -i times the weak derivative. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

private theorem scalarSchwartzVector_compact_toLp (φ : CompactSchwartzTest) (r : R) :
    (scalarSchwartzVector φ.val r).toLp 2 (volume : Measure Spatial.EuclideanSpace3) =
      residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ) := by
  rw [scalarSchwartzVector_toLp]
  rfl

private theorem schwartzMomentumDerivative_compact_vector_toLp
    (j : Fin 3) (φ : CompactSchwartzTest) (r : R) :
    (schwartzMomentumDerivative j (scalarSchwartzVector φ.val r)).toLp 2
        (volume : Measure Spatial.EuclideanSpace3) =
      (-Complex.I) • residualElectronBasisLift r
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) := by
  apply Lp.ext
  filter_upwards [(schwartzMomentumDerivative j (scalarSchwartzVector φ.val r)).coeFn_toLp 2
      (volume : Measure Spatial.EuclideanSpace3),
    Lp.coeFn_smul (-Complex.I) (residualElectronBasisLift r
      (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ))),
    residualElectronBasisLift_ae r (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),
    CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.coordinateDerivative j φ)] with x hp hs hl hd
  rw [hp,hs,Pi.smul_apply,hl,hd]
  change (-Complex.I) • fderiv ℝ (fun z => φ.val z • r) x (momentumAxis j) =
    (-Complex.I) • (fderiv ℝ φ.val x (momentumAxis j) • r)
  have hφ : Differentiable ℝ (φ.val : Spatial.EuclideanSpace3 → ℂ) :=
    (φ.val.smooth (⊤ : ℕ∞)).differentiable (by simp)
  rw [((hφ x).hasFDerivAt.smul_const r).fderiv]
  rfl

/-- Every original momentum graph pair has the required weak derivative,
with the exact factor i and conjugate-first inner convention. -/
theorem momentum_graph_implies_residual_weak_derivative (j : Fin 3)
    (U V : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hUV : (U,V) ∈ (momentumOperator (H := R) j).graph)
    (φ : CompactSchwartzTest) (r : R) :
    ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),Complex.I • V⟫_ℂ =
      -⟪residualElectronBasisLift r
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)),U⟫_ℂ := by
  have h := momentum_graph_implies_weak j U V hUV φ.toSmoothScalarTest r
  have hφ : φ.toSmoothScalarTest.toSchwartzMap = φ.val := by ext x; rfl
  rw [hφ,schwartzMomentumDerivative_compact_vector_toLp,scalarSchwartzVector_compact_toLp] at h
  simp only [inner_smul_left,map_neg,Complex.conj_I,neg_neg] at h
  rw [inner_smul_right,← h]
  simp [← mul_assoc,Complex.I_mul_I]

/-- The physical value and the three genuine weak derivatives in the fixed
four-component graph order. -/
def residualElectronFirstCoordinates
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) : ResidualElectronSobolevAmbient R :=
  WithLp.toLp 2 (fun β => match sobolevOrderOneIndexEquiv.symm β with
    | none => U
    | some j => D j)

@[simp] theorem residualElectronFirstCoordinates_zero
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1) = U := by
  change (match sobolevOrderOneIndexEquiv.symm (sobolevOrderOneIndexEquiv none) with
    | none => U | some j => D j) = U
  simp only [Equiv.symm_apply_apply]

@[simp] theorem residualElectronFirstCoordinates_first
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) (j : Fin 3) :
    residualElectronFirstCoordinates U D (sobolevFirstIndex j) = D j := by
  change (match sobolevOrderOneIndexEquiv.symm (sobolevOrderOneIndexEquiv (some j)) with
    | none => U | some i => D i) = D j
  simp only [Equiv.symm_apply_apply]

theorem residualElectronFirstCoordinates_mem
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hD : ∀ j : Fin 3, (U,(-Complex.I) • D j) ∈ (momentumOperator (H := R) j).graph) :
    residualElectronFirstCoordinates U D ∈ residualElectronSobolevGraph R := by
  apply (mem_residualElectronSobolevGraph _).mpr
  intro β φ r
  obtain ⟨o,rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
      change ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
        residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1)⟫_ℂ =
        (-1:ℂ)^(SobolevMultiIndex.zero 1).degree * ⟪residualElectronBasisLift r
          (CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ)),
          residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1)⟫_ℂ
      rw [sobolevTestDerivative_zero]
      simp [SobolevMultiIndex.degree,SobolevMultiIndex.zero]
  | some j =>
      change ⟪residualElectronBasisLift r (CompactSchwartzTest.toLp 2 φ),
        residualElectronFirstCoordinates U D (sobolevFirstIndex j)⟫_ℂ =
        (-1:ℂ)^(sobolevFirstIndex j).degree * ⟪residualElectronBasisLift r
          (CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex j) φ)),
          residualElectronFirstCoordinates U D (SobolevMultiIndex.zero 1)⟫_ℂ
      rw [residualElectronFirstCoordinates_first,residualElectronFirstCoordinates_zero,sobolevTestDerivative_firstIndex]
      have hd : (sobolevFirstIndex j).degree = 1 := by
        unfold sobolevFirstIndex
        rw [SobolevMultiIndex.degree_increment]
        simp [SobolevMultiIndex.degree,SobolevMultiIndex.zero]
      rw [hd,pow_one,neg_one_mul]
      have h := momentum_graph_implies_residual_weak_derivative j U ((-Complex.I) • D j) (hD j) φ r
      simpa only [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using h

def residualElectronSobolevOfMomentum
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hD : ∀ j : Fin 3, (U,(-Complex.I) • D j) ∈ (momentumOperator (H := R) j).graph) :
    ResidualElectronSobolevSpace R := ⟨residualElectronFirstCoordinates U D,residualElectronFirstCoordinates_mem U D hD⟩

open Spatial.Bosons

/-- Every original finite-energy form state belongs to the physical electron H¹ graph. -/
theorem exists_freeForm_electronSobolevGraph (u : Spatial.Bosons.FreeFormDomain) :
    ∃ G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace,
      G.val (SobolevMultiIndex.zero 1) = (u.val : Spatial.Bosons.ElectronPhononSpace) ∧
      ∀ j : Fin 3, ∃ hj : (u.val : Spatial.Bosons.ElectronPhononSpace) ∈ (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain,
        G.val (sobolevFirstIndex j) = Complex.I •
          momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j ⟨(u.val : Spatial.Bosons.ElectronPhononSpace),hj⟩ := by
  let hj (j : Fin 3) := (electronLocalization_form_momentum_domination j u).choose
  let V (j : Fin 3) := momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j ⟨(u.val : Spatial.Bosons.ElectronPhononSpace),hj j⟩
  let D (j : Fin 3) := Complex.I • V j
  have hD (j : Fin 3) : ((u.val : Spatial.Bosons.ElectronPhononSpace),(-Complex.I) • D j) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
    have he : (-Complex.I) • D j = V j := by
      simp only [D,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    rw [he]
    exact (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph ⟨(u.val : Spatial.Bosons.ElectronPhononSpace),hj j⟩
  refine ⟨residualElectronSobolevOfMomentum (u.val : Spatial.Bosons.ElectronPhononSpace) D hD,?_,?_⟩
  · exact residualElectronFirstCoordinates_zero _ _
  · intro j
    exact ⟨hj j,residualElectronFirstCoordinates_first _ _ j⟩

end Spatial.Analysis
