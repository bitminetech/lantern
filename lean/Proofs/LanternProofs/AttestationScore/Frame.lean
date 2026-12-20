import LanternProofs.AttestationScore.Path

namespace Lantern.Reference.AttestationScore
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

structure Backend (S : Type) where
  mem : S → Memory
  segment : S → S → List Tick → Prop
  chain : ∀ {u v w xs ys}, segment u v xs → segment v w ys → segment u w (xs++ys)
  start : S → Prop
  initRows : S → Prop
  initSum : S → Prop
  vtest : Nat → Nat → Nat → S → Prop
  select : Nat → Nat → Nat → S → Prop
  latestTest : Nat → Nat → Nat → S → Prop
  modeTest : Nat → Nat → Nat → Nat → S → Prop
  parentTest : Nat → Nat → Nat → Nat → S → Prop
  parentStatus : Nat → Nat → Nat → Nat → Nat → S → Prop
  slotTest : Nat → Nat → Nat → Nat → S → Prop
  bitTest : Nat → Nat → Nat → Nat → S → Prop
  fullTest : Nat → Nat → Nat → Nat → S → Prop
  setFull : Nat → Nat → Nat → Nat → S → Prop
  setEmpty : Nat → Nat → Nat → Nat → S → Prop
  setPending : Nat → Nat → Nat → Nat → S → Prop
  walkTest : Nat → Nat → Nat → Nat → Nat → S → Prop
  stepUp : Nat → Nat → Nat → Nat → S → Prop
  follow : Nat → Nat → Nat → Nat → Nat → S → Prop
  sameRoot : Nat → Nat → Nat → Nat → Nat → S → Prop
  pendingTest : Nat → Nat → Nat → Nat → S → Prop
  matchStatus : Nat → Nat → Nat → Nat → S → Prop
  addWeight : Nat → Nat → Nat → S → Prop
  carry : Nat → Nat → Nat → S → Prop
  nextV : Nat → Nat → Nat → S → Prop
  finalTest : Nat → S → Prop
  publish : Nat → S → Prop
  overflow : S → Prop
  unknown : S → Prop
  done : Answer → S → Prop

end Lantern.Reference.AttestationScore
