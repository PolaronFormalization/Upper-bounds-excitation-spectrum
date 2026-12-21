import ExcitationUpperBound
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Inspect the public results together with all of their proof dependencies. -/

#check @ExcitationUpperBound.excitation_upper_bound
#check @ExcitationUpperBound.excitation_upper_bound_zero
#print axioms ExcitationUpperBound.excitation_upper_bound
#print axioms ExcitationUpperBound.excitation_upper_bound_zero

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`ExcitationUpperBound.excitation_upper_bound,
                `ExcitationUpperBound.excitation_upper_bound_zero] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Expected theorem {name}"
    let axioms ← collectAxioms name
    for a in axioms do
      if !allowed.contains a then
        throwError "Unexpected axiom {a} in {name}"
  logInfo "MAIN_THEOREM_AUDIT_PASSED"
