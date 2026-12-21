import ExcitationUpperBound.Fock.Number.NumberCutoffEnergy
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
open Spatial.Analysis

/-- The actual unscaled N^(1/2) W(f) E_N map on the original Fock space. -/
def cutoffWeylNumberRoot (f : Spatial.Bosons.OneBoson) (N : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (numberHalfExtended f).comp (numberCutoffFormLift N)

/-- Bounded Gram compression of the original conjugated number. The exact
E_N W(f)^* N W(f) E_N action is proved below on every original vector. -/
def cutoffWeylNumberCompression (f : Spatial.Bosons.OneBoson) (N : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (cutoffWeylNumberRoot f N).adjoint.comp (cutoffWeylNumberRoot f N)

theorem cutoffWeylNumberRoot_action (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    cutoffWeylNumberRoot f N u=Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)
      (numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput N u))) := by
  have h := numberHalfExtended_graph f (numberCutoffFormLift N u)
  rw [numberCutoffFormLift_embedding] at h
  change (Spatial.Bosons.weylUnitary f (cutoff Spatial.Bosons.Sector N u),cutoffWeylNumberRoot f N u) ∈ (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).graph at h
  exact (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).mem_graph_snd_inj h ((Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).mem_graph _) rfl

theorem cutoffWeylNumberRoot_bound (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖cutoffWeylNumberRoot f N u‖ ≤ (Real.sqrt (N:ℝ)+‖f‖)*‖u‖ := by
  have h := numberHalfExtended_sharp f (numberCutoffFormLift N u)
  rw [numberCutoffFormLift_embedding] at h
  calc
    _ ≤ ‖numberHalfMap (numberCutoffFormLift N u)‖+‖f‖*‖cutoff Spatial.Bosons.Sector N u‖ := h
    _ ≤ Real.sqrt (N:ℝ)*‖u‖+‖f‖*‖u‖ := add_le_add
      (numberHalfMap_numberCutoffFormLift_bound N u)
      (mul_le_mul_of_nonneg_left (cutoff_norm_le Spatial.Bosons.Sector N u) (norm_nonneg f))
    _ = _ := by ring

theorem cutoffWeylNumberRoot_opNorm (f : Spatial.Bosons.OneBoson) (N : ℕ) :
    ‖cutoffWeylNumberRoot f N‖ ≤ Real.sqrt (N:ℝ)+‖f‖ :=
  (cutoffWeylNumberRoot f N).opNorm_le_bound (by positivity) (cutoffWeylNumberRoot_bound f N)

theorem cutoffWeylNumberCompression_action (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    cutoffWeylNumberCompression f N u=cutoff Spatial.Bosons.Sector N
      ((Spatial.Bosons.weylUnitary f).symm (Spatial.Bosons.numberOperator (weylNumberInput f (numberCutoffStrongInput N u)))) := by
  apply ext_inner_left ℂ
  intro x
  calc
    _ = inner ℂ (cutoffWeylNumberRoot f N x) (cutoffWeylNumberRoot f N u) :=
      (cutoffWeylNumberRoot f N).adjoint_inner_right x (cutoffWeylNumberRoot f N u)
    _ = inner ℂ
        (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput N x))))
        (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput N u)))) :=
      congrArg₂ (fun v w : Spatial.Bosons.BosonicFockSpace => inner ℂ v w)
        (cutoffWeylNumberRoot_action f N x) (cutoffWeylNumberRoot_action f N u)
    _ = inner ℂ (weylNumberInput f (numberCutoffStrongInput N x)).val
        (Spatial.Bosons.numberOperator (weylNumberInput f (numberCutoffStrongInput N u))) := number_half_pairing_on_number _ _
    _ = inner ℂ (cutoff Spatial.Bosons.Sector N x)
        ((Spatial.Bosons.weylUnitary f).symm (Spatial.Bosons.numberOperator (weylNumberInput f (numberCutoffStrongInput N u)))) := by
      have h := (Spatial.Bosons.weylUnitary f).inner_map_map (cutoff Spatial.Bosons.Sector N x)
        ((Spatial.Bosons.weylUnitary f).symm (Spatial.Bosons.numberOperator (weylNumberInput f (numberCutoffStrongInput N u))))
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      exact h
    _ = _ := cutoff_pairing Spatial.Bosons.Sector N x _

/-- The source positive-compression square bound, obtained from its actual
Gram representation, so no additive ambient-norm term appears. -/
theorem cutoffWeylNumberCompression_square_bound (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖cutoffWeylNumberCompression f N u‖^2 ≤
      (Real.sqrt (N:ℝ)+‖f‖)^2*‖cutoffWeylNumberRoot f N u‖^2 := by
  have h := (cutoffWeylNumberRoot f N).adjoint.le_opNorm (cutoffWeylNumberRoot f N u)
  rw [LinearIsometryEquiv.norm_map] at h
  have hb : ‖cutoffWeylNumberCompression f N u‖ ≤
      (Real.sqrt (N:ℝ)+‖f‖)*‖cutoffWeylNumberRoot f N u‖ :=
    h.trans (mul_le_mul_of_nonneg_right (cutoffWeylNumberRoot_opNorm f N) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg (cutoffWeylNumberCompression f N u))
    (by positivity : 0 ≤ (Real.sqrt (N:ℝ)+‖f‖)*‖cutoffWeylNumberRoot f N u‖)).mpr hb
  simpa only [mul_pow] using hs

end Spatial.Bosons
