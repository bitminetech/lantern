import LanternReference.SaturatingSub
import LanternProofs.AttestationScore.Access

namespace Lantern.Reference.AttestationScore
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

inductive Touch where
  | none
  | read (p : Nat)
  | write (p : Nat)

abbrev Tick := Nat × Touch

def Safe (a : Args) (l : List Tick) :=
  ∀ x ∈ l, match x.2 with
    | .none => True
    | .read p => Grant a false p
    | .write p => Grant a true p

theorem safeAppend {xs ys : List Tick} (x : Safe a xs) (y : Safe a ys) : Safe a (xs++ys) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (x z) (y z)

end Lantern.Reference.AttestationScore
