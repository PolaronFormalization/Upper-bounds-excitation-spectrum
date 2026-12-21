import ExcitationUpperBound.Analysis.Spectral.PositiveOperatorSquareRoot
import ExcitationUpperBound.Pekar.Electron.ReducedElectronProperties

/-!
# The square root of the reduced Pekar electron inverse

The operator below uses the original reduced inverse. Its continuous H¹ lift
is obtained from the already constructed electron energy Hilbert space. The
energy estimate is proved from the contraction lift, with no extra hypothesis
about an electron operator domain.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Spatial.Analysis

variable (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

/-- The bounded positive square root of the actual reduced electron inverse. -/
def pekarReducedInverseSquareRoot : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  Spatial.positiveOperatorSquareRoot
    (pekarReducedInverseL2 u hmass henergy r hr hpos hu)

theorem pekarReducedInverseSquareRoot_isPositive :
    (pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu).IsPositive :=
  Spatial.positiveOperatorSquareRoot_isPositive _

theorem pekarReducedInverseSquareRoot_comp_self :
    (pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu).comp
      (pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu) =
        pekarReducedInverseL2 u hmass henergy r hr hpos hu :=
  Spatial.positiveOperatorSquareRoot_comp_self _
    (pekarReducedInverseL2_positive u hmass henergy r hr hpos hu)

/-- The square root has a bounded lift to the original Sobolev H¹ space,
whose electron energy is at most the squared input norm. -/
theorem pekarReducedInverseSquareRoot_exists_h1_lift :
    ∃ T : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1,
      (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T =
        pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu ∧
      (∀ f, T f ∈ pekarElectronOrthogonal u) ∧
      (∀ f, pekarElectronForm u (T f) ≤ ‖f‖ ^ 2) := by
  let N := pekarElectronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := pekarElectronEnergyInner u hmass henergy r hr hpos hu
  let : NormedAddCommGroup (pekarElectronOrthogonal u) := N
  let : SeminormedAddCommGroup (pekarElectronOrthogonal u) := N.toSeminormedAddCommGroup
  let : Norm (pekarElectronOrthogonal u) := N.toNorm
  let : UniformSpace (pekarElectronOrthogonal u) := N.toMetricSpace.toUniformSpace
  let : Inner ℂ (pekarElectronOrthogonal u) := I.toInner
  let : InnerProductSpace ℂ (pekarElectronOrthogonal u) := I
  let : CompleteSpace (pekarElectronOrthogonal u) :=
    pekarElectronEnergy_complete u hmass henergy r hr hpos hu
  let J := pekarElectronEnergyInclusion u
  let R := pekarReducedInverseL2 u hmass henergy r hr hpos hu
  have hRJ : R = J.comp J.adjoint := rfl
  obtain ⟨U, hU, hJU⟩ := Spatial.positiveOperatorSquareRoot_exists_contraction_lift
    J R (pekarReducedInverseL2_positive u hmass henergy r hr hpos hu) hRJ
  let L : (pekarElectronOrthogonal u) →L[ℂ] SobolevWeakSpace 1 :=
    ⟨(pekarElectronOrthogonal u).subtype, continuous_subtype_val⟩
  refine ⟨L.comp U, ?_, ?_, ?_⟩
  · exact hJU
  · intro f
    exact (U f).property
  · intro f
    have hnorm : ‖U f‖ ≤ ‖f‖ := by
      calc
        ‖U f‖ ≤ ‖U‖ * ‖f‖ := U.le_opNorm f
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hU (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    have henergyNorm := pekarElectronEnergy_norm_sq u hmass henergy r hr hpos hu (U f)
    change ‖U f‖ ^ 2 = pekarElectronForm u (L (U f)) at henergyNorm
    change pekarElectronForm u (L (U f)) ≤ ‖f‖ ^ 2
    rw [← henergyNorm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm

/-- A chosen continuous H¹ lift of the reduced-inverse square root. -/
def pekarReducedInverseSquareRootH1 : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1 :=
  Classical.choose (pekarReducedInverseSquareRoot_exists_h1_lift u hmass henergy r hr hpos hu)

theorem pekarReducedInverseSquareRootH1_zeroth :
    (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp
      (pekarReducedInverseSquareRootH1 u hmass henergy r hr hpos hu) =
        pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu :=
  (Classical.choose_spec
    (pekarReducedInverseSquareRoot_exists_h1_lift u hmass henergy r hr hpos hu)).1

theorem pekarReducedInverseSquareRootH1_zeroth_apply (f : Spatial.OnePhonon) :
    (pekarReducedInverseSquareRootH1 u hmass henergy r hr hpos hu f).val
      (SobolevMultiIndex.zero 1) =
        pekarReducedInverseSquareRoot u hmass henergy r hr hpos hu f :=
  DFunLike.congr_fun
    (pekarReducedInverseSquareRootH1_zeroth u hmass henergy r hr hpos hu) f

theorem pekarReducedInverseSquareRootH1_orthogonal (f : Spatial.OnePhonon) :
    pekarReducedInverseSquareRootH1 u hmass henergy r hr hpos hu f ∈ pekarElectronOrthogonal u :=
  (Classical.choose_spec
    (pekarReducedInverseSquareRoot_exists_h1_lift u hmass henergy r hr hpos hu)).2.1 f

theorem pekarReducedInverseSquareRootH1_energy_le (f : Spatial.OnePhonon) :
    pekarElectronForm u (pekarReducedInverseSquareRootH1 u hmass henergy r hr hpos hu f) ≤ ‖f‖ ^ 2 :=
  (Classical.choose_spec
    (pekarReducedInverseSquareRoot_exists_h1_lift u hmass henergy r hr hpos hu)).2.2 f

/-- Each weak first derivative of the square root is a bounded L² operator. -/
def pekarReducedInverseSquareRootDerivative (j : Fin 3) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (sobolevCoordinateCLM 1 (sobolevFirstIndex j)).comp
    (pekarReducedInverseSquareRootH1 u hmass henergy r hr hpos hu)

theorem pekarReducedInverseSquareRootDerivative_apply (j : Fin 3) (f : Spatial.OnePhonon) :
    pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j f =
      (pekarReducedInverseSquareRootH1 u hmass henergy r hr hpos hu f).val
        (sobolevFirstIndex j) := rfl

theorem pekarReducedInverseSquareRootDerivative_norm_le (j : Fin 3) (f : Spatial.OnePhonon) :
    ‖pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j f‖ ≤
      ‖pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j‖ * ‖f‖ :=
  (pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j).le_opNorm f

/-- A finite bound for the full weak gradient of the square root. All three
coordinate derivatives act on every L² input. -/
theorem pekarReducedInverseSquareRoot_gradient_norm_sq_le (f : Spatial.OnePhonon) :
    (∑ j : Fin 3, ‖pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j f‖ ^ 2) ≤
      (∑ j : Fin 3, ‖pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j‖ ^ 2) *
        ‖f‖ ^ 2 := by
  calc
    _ ≤ ∑ j : Fin 3,
        ‖pekarReducedInverseSquareRootDerivative u hmass henergy r hr hpos hu j‖ ^ 2 * ‖f‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (pekarReducedInverseSquareRootDerivative_norm_le u hmass henergy r hr hpos hu j f)
    _ = _ := (Finset.sum_mul _ _ _).symm

end Spatial.Analysis
