import Lean.Elab.Tactic.Simp

/-!
Lightweight local `dsimp%` term elaborator (without importing `Mathlib`), used by
`LanternModels.RISCV64` to specialize `LeanRV64D.Functions.execute` per instruction
constructor at elaboration time.
-/
namespace Lantern.Models.SailElab

open Lean Elab Term Meta Parser Tactic

syntax (name := dsimpPercent) "dsimp%" optConfig (discharger)? (&" only")?
  (" [" withoutPosition((simpErase <|> simpLemma),*,?) "]")? ppSpace term : term

@[term_elab dsimpPercent]
def dsimpPercentElaborator : TermElab := fun stx expectedType => do
  let fresh ← mkFreshExprMVar default
  let go : TacticM Expr := do
    let e ← Term.elabTerm stx[5] expectedType
    let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false) (kind := .dsimp)
    let e ← instantiateMVars e
    let (dsimpResult, _) ← Meta.dsimp e ctx simprocs
    if dsimpResult == e then
      throwError "`dsimp%` made no progress"
    return dsimpResult
  go { elaborator := .anonymous } |>.run' { goals := [fresh.mvarId!] }

end Lantern.Models.SailElab
