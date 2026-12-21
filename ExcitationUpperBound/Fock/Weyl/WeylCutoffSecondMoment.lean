import ExcitationUpperBound.Fock.Weyl.CutoffWeylNumberSupport
noncomputable section
namespace Spatial.Bosons

/-- Exact second/first number-moment comparison from the original bounded
compression, before coupling scaling. No additive constant is present. -/
theorem weyl_number_second_moment_on_cutoff (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.numberOperator.domain)
    (hu : cutoff Spatial.Bosons.Sector N u.val=u.val) :
    ‖Spatial.Bosons.numberOperator (weylNumberInput f u)‖^2 ≤
      (Real.sqrt (N+1 : ℕ)+‖f‖)^2*
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput (weylNumberInput f u))‖^2 := by
  have he : numberCutoffStrongInput (N+1) u.val=u :=
    Subtype.ext (cutoff_fixed_of_le Spatial.Bosons.Sector N (N+1) (by omega) u.val hu)
  have hA : cutoffWeylNumberRoot f (N+1) u.val=
      Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput (weylNumberInput f u)) := by
    rw [cutoffWeylNumberRoot_action,he]
  have hG := cutoffWeylNumberCompression_on_cutoff f N u hu
  have hGn : ‖cutoffWeylNumberCompression f (N+1) u.val‖^2=‖Spatial.Bosons.numberOperator (weylNumberInput f u)‖^2 :=
    (congrArg (fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖^2) hG).trans
      (congrArg (fun r : ℝ => r^2) ((Spatial.Bosons.weylUnitary f).symm.norm_map (Spatial.Bosons.numberOperator (weylNumberInput f u))))
  calc
    _ = ‖cutoffWeylNumberCompression f (N+1) u.val‖^2 := hGn.symm
    _ ≤ (Real.sqrt (N+1 : ℕ)+‖f‖)^2*‖cutoffWeylNumberRoot f (N+1) u.val‖^2 :=
      cutoffWeylNumberCompression_square_bound f (N+1) u.val
    _ = _ := congrArg (fun v : Spatial.Bosons.BosonicFockSpace => (Real.sqrt (N+1 : ℕ)+‖f‖)^2*‖v‖^2) hA

/-- A hard cutoff itself supplies the strong number domain; the Weyl domain
is derived on the actual displaced vector, not imposed as an extra input. -/
theorem weyl_number_second_moment_cutoff (f : Spatial.Bosons.OneBoson) (N : ℕ) (u : Spatial.Bosons.BosonicFockSpace)
    (hu : cutoff Spatial.Bosons.Sector N u=u) :
    ∃ w : Spatial.Bosons.numberOperator.domain, w.val=Spatial.Bosons.weylUnitary f u ∧
      ‖Spatial.Bosons.numberOperator w‖^2 ≤ (Real.sqrt (N+1 : ℕ)+‖f‖)^2*
        ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberConjugationHalfInput w)‖^2 := by
  let v := numberCutoffStrongInput N u
  have hv : cutoff Spatial.Bosons.Sector N v.val=v.val :=
    congrArg (fun A : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace => A u) (cutoff_idempotent Spatial.Bosons.Sector N)
  refine ⟨weylNumberInput f v,?_,weyl_number_second_moment_on_cutoff f N v hv⟩
  exact congrArg (Spatial.Bosons.weylUnitary f) hu

end Spatial.Bosons
