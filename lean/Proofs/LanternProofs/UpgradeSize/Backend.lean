import LanternReference.SaturatingSub
import LanternProofs.UpgradeSize.Safety

namespace Lantern.Reference.UpgradeSize
open Lantern.Models Lantern.Contract
open StateCopySize (Row)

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
  scan : Nat → Nat → Nat → S → Prop
  advanceAt : Nat → Nat → Nat → S → Prop
  choose : Nat → Nat → S → Prop
  publishAt : Nat → S → Prop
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
    ∃ t, B.amount h pos z t ∧ B.segment s t (prepare isa a h z)
  query : ∀ {s h pos z rs}, Cursor m a h (z::rs) → B.amount h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then B.check h pos z t else B.failed t) ∧
      B.segment s t (UpgradeSize.query a h z isa)
  multiply : ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.extra ≤ z.row.limit → B.check h pos z s →
    ∃ t, (if z.used+z.request < cap then B.plus h pos z t else B.failed t) ∧
      B.segment s t (product a h isa)
  minimum : ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.used+z.request < cap → B.plus h pos z s →
    ∃ t, (if z.allotted+7 < cap then B.round h pos z t else B.failed t) ∧
      B.segment s t (reserve a h z isa)
  add : ∀ {s h pos} {z : Part}, pos < cap → z.allotted+7 < cap → B.round h pos z s →
    ∃ t, (if pos+z.space < cap then B.turnAt h (pos+z.space) t else B.failed t) ∧
      B.segment s t (advance isa)
  turn : ∀ {s h pos}, B.turnAt h pos s → ∃ t, B.row (h+48) pos t ∧ B.segment s t (UpgradeSize.turn isa)
  selectList : ∀ {s h pos}, Cursor m a h [] → B.row h pos s →
    ∃ t, (if a.field = 0 then B.publishAt pos t else B.choose h pos t) ∧
      B.segment s t (fetch a h isa ++ UpgradeSize.selectList a h isa)
  beginScan : ∀ {s h pos}, Cursor m a h [] → a.field ≠ 0 → B.choose h pos s →
    ∃ t, B.scan pos 0 a.count t ∧ B.segment s t
      (source a h isa ++ if a.other = 0 then [] else balances a h isa)
  more : ∀ {s i n pos}, i+(n+1) = a.count → pos < cap → B.scan pos i (n+1) s →
    ∃ t, (if plus a i pos < cap then B.advanceAt (plus a i pos) i (n+1) t else B.failed t) ∧
      B.segment s t (checks isa a i ++ bump isa a i)
  advanceScan : ∀ {s i n pos}, B.advanceAt pos i (n+1) s →
    ∃ t, B.scan pos (i+1) n t ∧ B.segment s t (scanNext isa a)
  last : ∀ {s i pos}, B.scan pos i 0 s →
    ∃ t, B.publishAt pos t ∧ B.segment s t (if a.other = 0 then testB isa else testD isa)
  report : ∀ {s pos}, pos < cap → B.publishAt pos s →
    ∃ t, B.done Status.OK t ∧ Output m a pos (B.mem t) ∧ B.segment s t (success isa a)
  error : ∀ {s}, B.failed s → ∃ t, B.done Status.INVALID_OVERFLOW t ∧ B.mem t = m ∧ B.segment s t (overflow isa)

end Lantern.Reference.UpgradeSize
