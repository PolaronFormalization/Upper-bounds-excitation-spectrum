import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplificationLaws
import ExcitationUpperBound.Trial.Electron.ElectronSobolevMomentum
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative

/-! Electron operators preserve the original full-space number graph. A scalar
H¹ lift additionally gives the original physical free-form domain, retaining
the genuine momentum and number actions. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {I : Type*}

local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)
local notation "NB" => Lp PhononNumberFormGraph 2
  (volume : Measure Spatial.EuclideanSpace3)
local notation "NU" => numberGraphBochnerUnitary
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)

def electronNumberGraphBasis (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) :
    HilbertBasis I ℂ PhononNumberFormGraph :=
  HilbertBasis.ofRepr (phononNumberFormGraphCoordinates.trans b.repr)

/-- The same electron operator on the actual complete number-half graph. -/
def electronNumberGraphAmplification (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) : NG →L[ℂ] NG :=
  (NU).toLinearIsometry.toContinuousLinearMap.comp
    ((electronOperatorAmplification (electronNumberGraphBasis b) A).comp
      (NU).symm.toLinearIsometry.toContinuousLinearMap)

theorem electronNumberGraphAmplification_norm_le
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) :
    ‖electronNumberGraphAmplification b A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖NU (electronOperatorAmplification (electronNumberGraphBasis b) A ((NU).symm u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((electronOperatorAmplification (electronNumberGraphBasis b) A).le_opNorm _).trans
    (by simpa only [LinearIsometryEquiv.norm_map] using
      (mul_le_mul_of_nonneg_right
        (electronOperatorAmplification_norm_le (electronNumberGraphBasis b) A)
        (norm_nonneg ((NU).symm u))))

/-- The graph lift represents the very same physical electron action. -/
theorem electronNumberGraphAmplification_ambient
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (A : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (u : NG) :
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
      electronNumberGraphAmplification b A u).val =
        electronOperatorAmplification b A
          (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val := by
  change numberGraphIncludeL2 volume Spatial.Bosons.Sector (1/2) (by norm_num)
      (electronOperatorAmplification (electronNumberGraphBasis b) A ((NU).symm u)) = _
  have h := congrArg (fun L : NB →L[ℂ] Spatial.Bosons.ElectronPhononSpace => L ((NU).symm u))
    (electronOperatorAmplification_naturality (electronNumberGraphBasis b) b A
      (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num)))
  change electronOperatorAmplification b A
      (numberGraphIncludeL2 volume Spatial.Bosons.Sector (1/2) (by norm_num) ((NU).symm u)) = _ at h
  rw [numberGraphInclude_physical_identity] at h
  exact h.symm

theorem physicalNumberGraph_rootNumber_mem (u : NG) :
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val ∈
      (Spatial.Bosons.physicalNumberPower (1/2)).domain := by
  have h := numberGraphInclude_numberHalf_graph ((NU).symm u)
  rw [numberGraphInclude_physical_identity] at h
  exact (Spatial.Bosons.physicalNumberPower (1/2)).mem_domain_of_mem_graph h

/-- Applying an actual scalar H¹ lift to a number-graph vector gives a
vector in the original physical free-form domain. -/
theorem electronSobolevAmplification_freeForm_mem
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (u : NG) :
    electronOperatorAmplification b
      ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T)
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val ∈
        freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  constructor
  · rw [freeMomentumModulus_eq_absoluteMomentumPower]
    exact residualElectronSobolev_absoluteMomentum_mem
      (electronSobolevAmplification b T
        (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val)
  · rw [← electronNumberGraphAmplification_ambient]
    exact physicalNumberGraph_rootNumber_mem _

def electronSobolevFreeFormInput (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (u : NG) : Spatial.Bosons.FreeFormDomain :=
  show freeFormOperator.domain from
    ⟨electronOperatorAmplification b
      ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T)
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val,
        electronSobolevAmplification_freeForm_mem b T u⟩

theorem electronSobolevFreeFormInput_ambient
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (u : NG) :
    Spatial.Bosons.freeFormDomainInclusion (electronSobolevFreeFormInput b T u) =
      electronOperatorAmplification b
        ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T)
        (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val := by
  rw [freeFormDomainInclusion_apply]
  rfl

theorem electronSobolevFreeFormInput_number
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (u : NG) :
    freeFormNumberMap (electronSobolevFreeFormInput b T u) =
      electronNumberGraphAmplification b
        ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T) u := by
  apply Subtype.ext
  exact (freeFormNumberMap_ambient _).trans
    ((electronSobolevFreeFormInput_ambient b T u).trans
      (electronNumberGraphAmplification_ambient b _ u).symm)

theorem electronSobolevFreeFormInput_momentum
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (u : NG) (j : Fin 3) :
    freeFormMomentumMap j (electronSobolevFreeFormInput b T u) =
      (-Complex.I) • electronOperatorAmplification b
        ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).comp T)
        (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val := by
  let F := electronSobolevFreeFormInput b T u
  have hg := (commutatorMomentum_graph j _ _).mp
    ((electronMomentumCoordinate j).mem_graph (freeFormMomentumInputLinear j F))
  change (F.val, freeFormMomentumMap j F) ∈
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph at hg
  exact (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj hg
    (electronSobolevAmplification_momentum_graph b T
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val j) rfl

/-- The derivative also retains the actual number-half graph. -/
theorem electronSobolevFreeFormInput_momentum_number
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (u : NG) (j : Fin 3) :
    freeFormMomentumMap j (electronSobolevFreeFormInput b T u) =
      (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
        (-Complex.I) • electronNumberGraphAmplification b
          ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).comp T) u).val := by
  rw [electronSobolevFreeFormInput_momentum]
  change _ = (-Complex.I) • (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from
    electronNumberGraphAmplification b
      ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).comp T) u).val
  rw [electronNumberGraphAmplification_ambient]

/-- Testing against the original number graph determines the ambient norm;
the density is inherited from the original free-form inclusion. -/
theorem norm_le_of_physicalNumberGraph_inner_bound (w : Spatial.Bosons.ElectronPhononSpace)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : NG, ‖⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val, w⟫_ℂ‖ ≤
      C * ‖(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from u).val‖) :
    ‖w‖ ≤ C := by
  have hall : ∀ v : Spatial.Bosons.ElectronPhononSpace, ‖⟪v,w⟫_ℂ‖ ≤ C * ‖v‖ := by
    intro v
    refine freeFormDomainInclusion_dense.induction_on
      (p := fun z => ‖⟪z,w⟫_ℂ‖ ≤ C * ‖z‖) v ?_ ?_
    · exact isClosed_le (continuous_id.inner continuous_const).norm
        (continuous_const.mul continuous_norm)
    · intro v
      simpa only [freeFormNumberMap_ambient] using h (freeFormNumberMap v)
  have hw := hall w
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm] at hw
  nlinarith [norm_nonneg w]

end Spatial.Analysis
