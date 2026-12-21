import ExcitationUpperBound.Fock.DisplacedNumberSecondMoment
import ExcitationUpperBound.Analysis.BochnerDiagonalGraphs
import StrongCoupling.Spatial.Fock.Amplification

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The actual strong number output, recovered from the compression on the
    original cutoff subspace. -/
def cutoffWeylStrongNumberOutput (f : Spatial.Bosons.OneBoson) (N : ℕ) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (cutoffWeylNumberCompression f (N + 1))

theorem cutoffWeylStrongNumberOutput_action (f : Spatial.Bosons.OneBoson) (N : ℕ)
    (u : Spatial.Bosons.numberOperator.domain) (hu : cutoff Spatial.Bosons.Sector N u.val = u.val) :
    cutoffWeylStrongNumberOutput f N u.val = Spatial.Bosons.numberOperator (weylNumberInput f u) := by
  change Spatial.Bosons.weylUnitary f (cutoffWeylNumberCompression f (N + 1) u.val) = _
  rw [cutoffWeylNumberCompression_on_cutoff f N u hu,
    LinearIsometryEquiv.apply_symm_apply]

theorem bochnerWeylCutoff_number_graphs (f : Spatial.Bosons.OneBoson) (N : ℕ)
    (U : BochnerFock μ Spatial.Bosons.Sector) (hU : amplify μ (cutoff Spatial.Bosons.Sector N) U = U) :
    let W := amplify μ (Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U
    (W, amplify μ (cutoffWeylStrongNumberOutput f N) U) ∈
      (bochnerDiagonal μ Spatial.Bosons.Sector (fun n => (n : ℝ))).graph ∧
    (W, amplify μ (cutoffWeylNumberRoot f (N + 1)) U) ∈
      (bochnerNumberPower μ Spatial.Bosons.Sector (1 / 2)).graph := by
  have hc : ∀ᵐ x ∂μ, cutoff Spatial.Bosons.Sector N (U x) = U x := by
    have h := amplify_ae μ (cutoff Spatial.Bosons.Sector N) U
    rw [hU] at h
    exact h.symm
  have hw := amplify_ae μ (Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U
  have hn := amplify_ae μ (cutoffWeylStrongNumberOutput f N) U
  have hh := amplify_ae μ (cutoffWeylNumberRoot f (N + 1)) U
  constructor
  · apply (bochnerDiagonal_graph_iff_ae μ Spatial.Bosons.Sector (fun n => (n : ℝ)) _ _).mpr
    filter_upwards [hc, hw, hn] with x hx hW hN
    rw [hW, hN]
    let v := numberCutoffStrongInput N (U x)
    have hv : v.val = U x := hx
    have hcv : cutoff Spatial.Bosons.Sector N v.val = v.val := by rw [hv]; exact hx
    have he := cutoffWeylStrongNumberOutput_action f N v hcv
    rw [hv] at he
    rw [he]
    exact Spatial.Bosons.numberOperator.mem_graph_iff.mpr ⟨weylNumberInput f v, congrArg (Spatial.Bosons.weylUnitary f) hv, rfl⟩
  · apply (bochnerDiagonal_graph_iff_ae μ Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient (1 / 2)) _ _).mpr
    filter_upwards [hc, hw, hh] with x hx hW hH
    rw [hW, hH]
    have hM : cutoff Spatial.Bosons.Sector (N + 1) (U x) = U x :=
      cutoff_fixed_of_le Spatial.Bosons.Sector N (N + 1) (by omega) (U x) hx
    rw [cutoffWeylNumberRoot_action]
    exact (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1 / 2)).mem_graph_iff.mpr
      ⟨numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput (N + 1) (U x))),
        congrArg (Spatial.Bosons.weylUnitary f) hM, rfl⟩

end Spatial.Bosons
