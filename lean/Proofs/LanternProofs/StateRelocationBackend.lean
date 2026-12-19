import LanternProofs.StateRelocationPath

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

open StateCopySize (Scan failAt failSum failRound failProduct)
open Lantern.Proofs.StoreCopy (Moved)
variable {S : Type} {s : S} {isa : Isa} {ns : List Nat}

structure Backend (S : Type) where
  mem : S → Memory
  segment : S → S → List Tick → Prop
  chain : ∀ {u v w xs ys}, segment u v xs → segment v w ys → segment u w (xs++ys)
  start : S → Prop
  row : Memory → Nat → Nat → S → Prop
  field : Memory → Nat → Nat → Part → S → Prop
  scan : Memory → Nat → Nat → Part → Nat → Nat → S → Prop
  ready : Memory → Nat → Nat → Part → S → Prop
  amount : Memory → Nat → Nat → Part → S → Prop
  check : Memory → Nat → Nat → Part → S → Prop
  plus : Memory → Nat → Nat → Part → S → Prop
  round : Memory → Nat → Nat → Part → S → Prop
  turnAt : Memory → Nat → Nat → S → Prop
  failed : Memory → S → Prop
  done : Nat → S → Prop

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  init : ∀ {s}, B.start s → ∃ b t, B.row b 8 a.fixed t ∧ Stable m a b ∧
    (a.fixed ≤ a.capacity → Moved m b (a.state+8) (a.out+8) (a.fixed-8)) ∧
    B.segment s t (opening a isa)
  move : ∀ {b s h pos z rs}, Stable m a b → Place m a h pos (z::rs) → pos < cap →
    B.amount b h pos z s → ∃ c t, B.ready c h pos z t ∧ Stable m a c ∧
    (pos + z.used ≤ a.capacity → Update m b c a z pos) ∧ B.segment s t (relocate isa a h pos z)
  load : ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → B.row b h pos s →
    ∃ t, B.field b h pos z t ∧ B.segment s t (fetch a h isa ++ fields a h z isa)
  simple : ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride ≠ 0 → B.field b h pos z s →
    ∃ t, B.amount b h pos z t ∧ B.segment s t (flat isa)
  beginScan : ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride = 0 → B.field b h pos z s →
    ∃ t, B.scan b h pos z 0 z.sizes.length t ∧ B.segment s t (nested a z isa)
  more : ∀ {b s h pos z rs i n ns}, Stable m a b → Cursor m a.plan h (z::rs) → Scan m a.plan z i (n::ns) →
    B.scan b h pos z i (ns.length+1) s → ∃ t, B.scan b h pos z (i+n) ns.length t ∧
      B.segment s t (scanTest isa ++ scanStep a z i isa)
  last : ∀ {b s h pos} {z : Part} {i}, Stable m a b → i = z.used → B.scan b h pos z i 0 s →
    ∃ t, B.amount b h pos z t ∧ B.segment s t (scanTest isa)
  query : ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → B.ready b h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then B.check b h pos z t else B.failed b t) ∧
      B.segment s t (BeaconStateCopy.query a h z isa)
  multiply : ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.extra ≤ z.row.limit → B.check b h pos z s →
    ∃ t, (if z.used+z.request < cap then B.plus b h pos z t else B.failed b t) ∧
      B.segment s t (product a h isa)
  minimum : ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.used+z.request < cap → B.plus b h pos z s →
    ∃ t, (if z.allotted+7 < cap then B.round b h pos z t else B.failed b t) ∧
      B.segment s t (reserve a h z isa)
  add : ∀ {b s h pos} {z : Part}, Stable m a b → pos < cap → z.allotted+7 < cap → B.round b h pos z s →
    ∃ t, (if pos+z.space < cap then B.turnAt b h (pos+z.space) t else B.failed b t) ∧
      B.segment s t (advance isa)
  turn : ∀ {b s h pos}, Stable m a b → B.turnAt b h pos s → ∃ t, B.row b (h+48) pos t ∧ B.segment s t (BeaconStateCopy.turn isa)
  report : ∀ {b s h pos}, Stable m a b → Cursor m a.plan h [] → pos < cap →
    B.row b h pos s → ∃ t, B.done (status pos a.capacity) t ∧ B.mem t = b ∧
      B.segment s t (fetch a h isa ++ BeaconStateCopy.report a pos isa)
  error : ∀ {b s}, Stable m a b → B.failed b s →
    ∃ t, B.done Status.INVALID_OVERFLOW t ∧ B.mem t = b ∧ B.segment s t (overflow isa)

end Lantern.Proofs.BeaconStateCopy
