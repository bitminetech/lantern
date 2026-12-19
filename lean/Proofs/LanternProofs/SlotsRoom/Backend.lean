import LanternProofs.SlotsRoom.Safety

namespace Lantern.Reference.SlotsRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

variable {S : Type} {isa : Isa}

def status (a : Args) := if enough a then Status.OK else Status.BUFFER_TOO_SMALL

def Output (m : Memory) (a : Args) (b : Memory) :=
  HoldsU64 b a.out a.epochs ∧ (∀ q, ¬Writable a q → b q = m q)

structure Backend (S : Type) where
  mem : S → Memory
  segment : S → S → List Tick → Prop
  chain : ∀ {u v w xs ys}, segment u v xs → segment v w ys → segment u w (xs++ys)
  start : S → Prop
  floorOk : S → Prop
  crossed : S → Prop
  row : Nat → Nat → S → Prop
  atLimit : Nat → Nat → Part → S → Prop
  atEnd : Nat → Nat → Part → S → Prop
  atUsed : Nat → Nat → Part → S → Prop
  atNeed : Nat → Nat → Part → S → Prop
  onward : Nat → S → Prop
  atTrailer : Nat → S → Prop
  scratchAt : Nat → S → Prop
  epochAt : Nat → S → Prop
  pendingAt : Nat → S → Prop
  pending : S → Prop
  scanning : Nat → Nat → Nat → S → Prop
  probe : Nat → Nat → Nat → S → Prop
  advance : Nat → Nat → Nat → Nat → S → Prop
  publishAt : S → Prop
  failed : S → Prop
  done : Nat → S → Prop

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  init : ∀ {s}, B.start s →
    ∃ t, (if a.floor ≤ a.available then B.floorOk t else B.failed t) ∧ B.segment s t (first a isa)
  epochs : ∀ {s}, B.floorOk s → ∃ t, B.crossed t ∧ B.segment s t (SlotsRoom.epochs a isa)
  batches : ∀ {s}, B.crossed s → ∃ t, B.row 16 a.batches t ∧ B.segment s t (SlotsRoom.batches a isa)
  field : ∀ {s h steps z rs}, Cursor m a h (z::rs) → B.row h steps s →
    ∃ t, B.atLimit h steps z t ∧ B.segment s t (fetch a h isa)
  limit : ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps < cap → B.atLimit h steps z s →
    ∃ t, (if steps ≤ z.row.limit then B.atEnd h steps z t else B.failed t) ∧
      B.segment s t (SlotsRoom.limit a h isa)
  endOfPart : ∀ {s h steps z rs}, Cursor m a h (z::rs) → B.atEnd h steps z s →
    ∃ t, B.atUsed h steps z t ∧ B.segment s t (checkEnd a h z isa)
  used : ∀ {s h steps z rs}, Cursor m a h (z::rs) → B.atUsed h steps z s →
    ∃ t, B.atNeed h steps z t ∧ B.segment s t (checkUsed a h z isa)
  growth : ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps ≤ z.row.limit → B.atNeed h steps z s →
    ∃ t, (if steps*z.row.growth ≤ z.free then B.onward h t else B.failed t) ∧
      B.segment s t (checkNeed a h isa)
  turn : ∀ {s h}, B.onward h s →
    ∃ t, B.row (h+40) a.epochs t ∧ B.segment s t (SlotsRoom.turn isa)
  stop : ∀ {s h steps}, Cursor m a h [] → B.row h steps s →
    ∃ t, B.atTrailer h t ∧ B.segment s t (fetch a h isa)
  registry : ∀ {s h}, Cursor m a h [] → B.atTrailer h s →
    ∃ t, B.scratchAt h t ∧ B.segment s t (registryLoad a h isa)
  scratch : ∀ {s h}, Cursor m a h [] → a.need < cap → B.scratchAt h s →
    ∃ t, (if a.need ≤ a.available then B.epochAt h t else B.failed t) ∧
      B.segment s t (scratchCheck a h isa)
  epoch : ∀ {s h}, B.epochAt h s →
    ∃ t, (if a.epochs = 0 then B.publishAt t else B.pendingAt h t) ∧ B.segment s t (epochTest isa)
  prior : ∀ {s h}, Cursor m a h [] → B.pendingAt h s →
    ∃ t, (if a.prev = 0 then B.publishAt t else B.pending t) ∧ B.segment s t (pendingTest a h isa)
  beginScan : ∀ {s}, Pending m a → B.pending s →
    ∃ t, B.scanning (a.state+a.current) a.sizes.length (a.current-a.prior) t ∧
      B.segment s t (SlotsRoom.beginScan a isa)
  more : ∀ {s p n ns left}, Walk m a p (n::ns) → B.scanning p (n::ns).length left s →
    ∃ t, B.probe p (n::ns).length left t ∧ B.segment s t (scanTest isa)
  item : ∀ {s p n ns left}, Walk m a p (n::ns) → left < cap → B.probe p (n::ns).length left s →
    ∃ t, (if n ≤ left then B.advance p ns.length left n t else B.failed t) ∧
      B.segment s t (SlotsRoom.item p isa)
  next : ∀ {s p remaining left n}, n ≤ left → B.advance p remaining left n s →
    ∃ t, B.scanning (p+n) remaining (left-n) t ∧ B.segment s t (SlotsRoom.next isa)
  empty : ∀ {s p left}, B.scanning p 0 left s →
    ∃ t, B.publishAt t ∧ B.segment s t (scanTest isa)
  report : ∀ {s}, B.publishAt s →
    ∃ t, B.done Status.OK t ∧ Output m a (B.mem t) ∧ B.segment s t (SlotsRoom.report a isa)
  error : ∀ {s}, B.failed s →
    ∃ t, B.done Status.BUFFER_TOO_SMALL t ∧ B.mem t = m ∧ B.segment s t (fail isa)

end Lantern.Reference.SlotsRoom
