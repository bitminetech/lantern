import LanternReference.SaturatingSub
import LanternProofs.StateCopySize.Safety

namespace Lantern.Reference.StateCopySize
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {S : Type} {isa : Isa}

def status (n : Nat) := if n < cap then Status.OK else Status.INVALID_OVERFLOW

def Output (m : Memory) (a : Args) (n : Nat) (b : Memory) :=
  if n < cap then HoldsU64 b a.size n ∧ (∀ q, ¬Writable a q → b q = m q)
  else b = m

/-- The common induction runs along the actual execution prefixes. All
register and memory assertions at these points are supplied by the ISA. -/
structure Backend (S : Type) where
  mem : S → Memory
  segment : S → S → List Tick → Prop
  chain : ∀ {u v w xs ys}, segment u v xs → segment v w ys → segment u w (xs++ys)
  start : S → Prop
  row : Nat → Nat → S → Prop
  field : Nat → Nat → Part → S → Prop
  scan : Nat → Nat → Part → Nat → Nat → S → Prop
  amount : Nat → Nat → Part → S → Prop
  check : Nat → Nat → Part → S → Prop
  plus : Nat → Nat → Part → S → Prop
  round : Nat → Nat → Part → S → Prop
  turnAt : Nat → Nat → S → Prop
  failed : S → Prop
  done : Nat → S → Prop

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  init : ∀ {s}, B.start s → ∃ t, B.row 8 a.fixed t ∧ B.segment s t (opening a isa)
  load : ∀ {s h pos z rs}, Cursor m a h (z::rs) → B.row h pos s →
    ∃ t, B.field h pos z t ∧ B.segment s t (fetch a h isa ++ fields a h z isa)
  simple : ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.row.stride ≠ 0 → B.field h pos z s →
    ∃ t, B.amount h pos z t ∧ B.segment s t (flat isa)
  beginScan : ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.row.stride = 0 → B.field h pos z s →
    ∃ t, B.scan h pos z 0 z.sizes.length t ∧ B.segment s t (nested a z isa)
  more : ∀ {s h pos z rs i n ns}, Cursor m a h (z::rs) → Scan m a z i (n::ns) →
    B.scan h pos z i (ns.length+1) s → ∃ t, B.scan h pos z (i+n) ns.length t ∧
      B.segment s t (scanTest isa ++ scanStep a z i isa)
  last : ∀ {s h pos} {z : Part} {i}, i = z.used → B.scan h pos z i 0 s →
    ∃ t, B.amount h pos z t ∧ B.segment s t (scanTest isa)
  query : ∀ {s h pos z rs}, Cursor m a h (z::rs) → B.amount h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then B.check h pos z t else B.failed t) ∧
      B.segment s t (StateCopySize.query a h z isa)
  multiply : ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.extra ≤ z.row.limit → B.check h pos z s →
    ∃ t, (if z.used+z.request < cap then B.plus h pos z t else B.failed t) ∧
      B.segment s t (product a h isa)
  minimum : ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.used+z.request < cap → B.plus h pos z s →
    ∃ t, (if z.allotted+7 < cap then B.round h pos z t else B.failed t) ∧
      B.segment s t (reserve a h z isa)
  add : ∀ {s h pos} {z : Part}, pos < cap → z.allotted+7 < cap → B.round h pos z s →
    ∃ t, (if pos+z.space < cap then B.turnAt h (pos+z.space) t else B.failed t) ∧
      B.segment s t (advance isa)
  turn : ∀ {s h pos}, B.turnAt h pos s → ∃ t, B.row (h+48) pos t ∧ B.segment s t (StateCopySize.turn isa)
  report : ∀ {s h pos}, Cursor m a h [] → pos < cap → B.row h pos s →
    ∃ t, B.done Status.OK t ∧ Output m a pos (B.mem t) ∧
      B.segment s t (fetch a h isa ++ publish a isa ++ ok isa)
  error : ∀ {s}, B.failed s → ∃ t, B.done Status.INVALID_OVERFLOW t ∧ B.mem t = m ∧ B.segment s t (overflow isa)

end Lantern.Reference.StateCopySize
