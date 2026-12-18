import LanternReference.SaturatingSub
import LanternProofs.SrLayout.Safety

namespace Lantern.Reference.SrLayout
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c d : Memory} {i j k n p h pos : Nat} {r : Row} {rs : List Row}

/-- Counts on entry to one iteration of the level loop. -/
structure Acc (capacity n nodes bits : Nat) : Prop where
  small : n ≤ capacity
  nodesEq : nodes + (levels n).1 = (levels capacity).1
  bitsEq : bits + (levels n).2 = (levels capacity).2

theorem Acc.first (n : Nat) : Acc n n 0 0 := ⟨Nat.le_refl _,Nat.zero_add _,Nat.zero_add _⟩

theorem Acc.more {x y} (acc : Acc k n x y) (more : ¬n ≤ 1) :
    Acc k ((n+1)/2) (x+n) (y+(n+63)/64) := by
  obtain ⟨small,h1,h2⟩ := acc
  rw [levels, dite_eq_right more] at h1 h2
  simp only at h1 h2
  exact ⟨by omega,by omega,by omega⟩

theorem Acc.last {x y} (acc : Acc k n x y) (done : n ≤ 1) :
    x+n = (levels k).1 ∧ y+(n+63)/64 = (levels k).2 := by
  obtain ⟨_,h1,h2⟩ := acc
  rw [levels, dite_eq_left done] at h1 h2
  exact ⟨h1,h2⟩

variable {S : Type} {isa : Isa}

/-- Concrete cut points and execution prefixes of one ISA. The state includes
the Sail machine on RISC-V. Every block is established on decoded code. -/
structure Backend (S : Type) where
  mem : S → Memory
  segment : S → S → List Tick → Prop
  chain : ∀ {u v w xs ys}, segment u v xs → segment v w ys → segment u w (xs++ys)
  start : S → Prop
  row : Nat → Nat → S → Prop
  level : Nat → Nat → Row → Nat → Nat → Nat → S → Prop
  total : Nat → Nat → Row → S → Prop
  mode : Nat → Nat → Row → S → Prop
  bits : Nat → Nat → Row → Nat → Nat → S → Prop
  turnAt : Nat → Nat → S → Prop
  reportAt : S → Prop
  done : S → Prop

def Backend.atRows (B : Backend S) (h pos : Nat) (rs : List Row) (s : S) :=
  if rs = [] then B.reportAt s else B.row h pos s

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  init : ∀ {s}, B.start s → ∃ t, B.row 24 (header a.rows) t ∧
    (∀ q, Writable a q → B.mem t q = m q) ∧ B.segment s t (opening a isa)
  prepare : ∀ {s h pos r rs}, Cursor m a h pos (r::rs) → B.row h pos s →
    ∃ t, B.level h pos r (r.cap a.count) 0 0 t ∧ B.mem t = B.mem s ∧
      B.segment s t (prepare a h r isa)
  more : ∀ {s h pos r rs n x y}, Cursor m a h pos (r::rs) →
    Acc (r.cap a.count) n x y → ¬n ≤ 1 → B.level h pos r n x y s →
    ∃ t, B.level h pos r ((n+1)/2) (x+n) (y+(n+63)/64) t ∧ B.mem t = B.mem s ∧
      B.segment s t (levelSum isa ++ halve isa)
  last : ∀ {s h pos r rs n x y}, Cursor m a h pos (r::rs) →
    Acc (r.cap a.count) n x y → n ≤ 1 → B.level h pos r n x y s →
    ∃ t, B.total h pos r t ∧ B.mem t = B.mem s ∧ B.segment s t (levelSum isa)
  position : ∀ {s h pos r rs}, Cursor m a h pos (r::rs) → B.total h pos r s →
    ∃ t, B.mode h pos r t ∧ B.mem t = B.mem s ∧ B.segment s t (position r isa)
  skip : ∀ {s h pos r rs}, Cursor m a h pos (r::rs) → a.trees = 0 → B.mode h pos r s →
    ∃ t, B.turnAt h (r.next a.count pos) t ∧ B.mem t = B.mem s ∧ B.segment s t (selectOut isa)
  header : ∀ {s h pos r rs}, Cursor m a h pos (r::rs) → a.trees ≠ 0 → B.mode h pos r s →
    ∃ t, B.bits h pos r 0 (levels (r.cap a.count)).2 t ∧
      Fill a (B.mem s) (B.mem t) (a.base+h) (r.fields a.count pos) ∧
      B.segment s t (selectOut isa ++ writeRow a h isa)
  clear : ∀ {s h pos r rs i n}, Cursor m a h pos (r::rs) → a.trees ≠ 0 →
    i+(n+1) = (levels (r.cap a.count)).2 → B.bits h pos r i (n+1) s →
    ∃ t, B.bits h pos r (i+1) n t ∧ Put a (B.mem s) (B.mem t) (a.base+r.dirty a.count pos+8*i) 0 ∧
      B.segment s t (clearTest isa ++ clearWord (a.base+r.dirty a.count pos+8*i) isa)
  cleared : ∀ {s h pos r rs i}, Cursor m a h pos (r::rs) → a.trees ≠ 0 →
    i = (levels (r.cap a.count)).2 → B.bits h pos r i 0 s →
    ∃ t, B.turnAt h (r.next a.count pos) t ∧ B.mem t = B.mem s ∧ B.segment s t (clearTest isa)
  turn : ∀ {s h pos r rs}, Cursor m a h pos (r::rs) → B.turnAt h (r.next a.count pos) s →
    ∃ t, B.atRows (h+48) (r.next a.count pos) rs t ∧ B.mem t = B.mem s ∧ B.segment s t (turn isa)
  final : ∀ {s}, B.reportAt s →
    ∃ t, B.done t ∧ Put a (B.mem s) (B.mem t) a.size a.need ∧ B.segment s t (report a isa)

end Lantern.Reference.SrLayout
