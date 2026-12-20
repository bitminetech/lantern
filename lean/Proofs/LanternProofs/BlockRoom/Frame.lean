import LanternProofs.BlockRoom.Math

namespace Lantern.Reference.BlockRoom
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
  vote : S → Prop
  legacy : S → Prop
  registry : S → Prop
  balances : S → Prop
  phase : S → Prop
  previousFlags : S → Prop
  currentFlags : S → Prop
  inactivity : S → Prop
  execution : S → Prop
  deposits : S → Prop
  withdrawals : S → Prop
  consolidations : S → Prop
  builders : S → Prop
  builderRows : S → Prop
  payments : S → Prop
  bid : S → Prop
  attStart : S → Prop
  payload : S → Prop
  finish : S → Prop
  succeed : S → Prop
  failed : S → Prop
  oldTest : Nat → Nat → Nat → S → Prop
  oldItem : Nat → Nat → Nat → S → Prop
  oldEnough : Nat → S → Prop
  newTest : Nat → Nat → Nat → S → Prop
  newItem : Nat → Nat → Nat → S → Prop
  newEnough : Nat → S → Prop
  curStart : S → Prop
  done : Nat → S → Prop

end Lantern.Reference.BlockRoom
