import LanternProofs.BoostApplies.Path

namespace Lantern.Reference.BoostApplies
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
  vtest : Nat → Nat → Nat → S → Prop
  select : Nat → Nat → Nat → S → Prop
  present : Nat → Nat → Nat → S → Prop
  addWeight : Nat → Nat → Nat → S → Prop
  nextV : Nat → Nat → Nat → S → Prop
  thresholdTest : Nat → S → Prop
  weak : S → Prop
  btest : Nat → Nat → S → Prop
  parentTest : Nat → Nat → S → Prop
  timeTest : Nat → Nat → S → Prop
  authorTest : Nat → Nat → S → Prop
  slotTest : Nat → Nat → S → Prop
  nextB : Nat → Nat → S → Prop
  allow : S → Prop
  deny : S → Prop
  overflow : S → Prop
  invalid : S → Prop
  done : Answer → S → Prop

end Lantern.Reference.BoostApplies
