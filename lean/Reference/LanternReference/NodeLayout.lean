import LanternReference.NodeSize

namespace Lantern.Reference.NodeLayout

open Lantern.Models Lantern.Contract NodeSize

structure Args where
  room : Nat
  required : Nat
  node : Nat
  extent : Nat
  r : Room

def argsList (a : Args) := [a.room,a.required,a.node]
def need (a : Args) := exactSize a.r
def responses (a : Args) := (a.r .responses).toNat

/-- The caller pairs the checked sizing result with the room that produced it.
No lower bound on the available capacity beyond the size word is assumed. -/
structure Entry (m : Memory) (a : Args) : Prop where
  roomFit : Fits a.room 152
  requiredFit : Fits a.required 8
  nodeFit : Fits a.node a.extent
  roomAligned : a.room % 8 = 0
  requiredAligned : a.required % 8 = 0
  nodeAligned : a.node % 8 = 0
  roomApart : Apart a.node a.extent a.room 152
  requiredApart : Apart a.node a.extent a.required 8
  header : 8 ≤ a.extent
  sizeEq : u64At m a.node = a.extent
  roomEq : decodeRoom m a.room = a.r
  valid : accepts a.r
  requiredEq : u64At m a.required = need a

theorem Entry.sized {m : Memory} {a : Args} (h : Entry m a) :
    checkedSize (decodeRoom m a.room) = .ok (UInt64.ofNat (u64At m a.required)) := by
  rw [h.roomEq,h.requiredEq,checkedSize_eq,ite_eq_left h.valid]
  rfl

def Readable (a : Args) (p : Address) :=
  Within a.room 152 p ∨ Within a.required 8 p ∨ Within a.node 8 p

def Writable (a : Args) (p : Address) := Within a.node a.extent p

def width (a : Args) (k : Nat) :=
  match (NodeSize.layout a.r)[k]? with
  | some p => p.exact
  | none => 0

def pos (a : Args) : Nat → Nat
  | 0 => fixedBytes
  | k+1 => pos a k + width a k

theorem end_eq (a : Args) : pos a 18 = need a := by
  simp [pos,width,need,exactSize,NodeSize.layout,Nat.add_assoc]

def responseAt (a : Args) (i : Nat) := pos a 17 + i * responseStride a.r

/-- The fixed offsets from include/lantern.inc and the embedded ByteList and Db headers.
Each entry names one u64 field. The sequence after these fields enumerates
the four header words of every response, skipping the response body. -/
inductive Location where
  | absolute (off : Nat)
  | embedded (part off : Nat)
  deriving DecidableEq

def location : Nat → Location
  | 0 => .absolute 168
  | 1 => .absolute 64
  | 2 => .absolute 72
  | 3 => .absolute 80
  | 4 => .absolute 88
  | 5 => .absolute 96
  | 6 => .absolute 104
  | 7 => .absolute 120
  | 8 => .absolute 128
  | 9 => .absolute 136
  | 10 => .absolute 144
  | 11 => .absolute 224
  | 12 => .absolute 232
  | 13 => .absolute 256
  | 14 => .absolute 264
  | 15 => .absolute 3592
  | 16 => .absolute 3600
  | 17 => .absolute 3664
  | 18 => .absolute 3672
  | 19 => .absolute 4240
  | 20 => .absolute 4248
  | 21 => .absolute 152
  | 22 => .absolute 160
  | 23 => .embedded 10 0
  | 24 => .embedded 10 8
  | 25 => .embedded 10 16
  | 26 => .absolute 408
  | 27 => .absolute 416
  | 28 => .embedded 11 0
  | 29 => .embedded 11 8
  | 30 => .embedded 11 16
  | 31 => .absolute 464
  | 32 => .absolute 472
  | 33 => .embedded 12 0
  | 34 => .absolute 5688
  | 35 => .absolute 5696
  | 36 => .absolute 5704
  | 37 => .absolute 5712
  | 38 => .absolute 5720
  | 39 => .absolute 5728
  | 40 => .absolute 5736
  | 41 => .absolute 5744
  | 42 => .absolute 5960
  | 43 => .absolute 5944
  | 44 => .absolute 5952
  | _ => .absolute 0

def offset (a : Args) (i : Nat) : Nat :=
  if i < 45 then
    match location i with
    | .absolute n => n
    | .embedded k d => pos a k + d
  else responseAt a ((i-45)/4) + (i-45)%4 * 8

def field (a : Args) : Nat → Nat
  | 0 => streamStride a.r
  | 1 => pos a 0
  | 3 => pos a 1
  | 5 => pos a 2
  | 7 => pos a 3
  | 9 => pos a 4
  | 11 => pos a 5
  | 13 => pos a 6
  | 15 => pos a 7
  | 17 => pos a 8
  | 19 => pos a 9
  | 21 => pos a 10
  | 22 => 1
  | 23 => width a 10
  | 24 => 24
  | 26 => pos a 11
  | 27 => 1
  | 28 => width a 11
  | 29 => 24
  | 31 => pos a 12
  | 32 => 1
  | 33 => width a 12
  | 34 => pos a 13
  | 36 => pos a 14
  | 38 => pos a 15
  | 40 => pos a 16
  | 42 => responseStride a.r
  | 43 => pos a 17
  | 44 => responses a
  | _ => 0

def words (a : Args) := 45 + responses a * 4
def cell (a : Args) (i : Nat) := a.node + offset a i
def touched (a : Args) (n : Nat) (p : Address) := ∃ i, i < n ∧ Within (cell a i) 8 p

def outcome (a : Args) := if a.extent < need a then Status.BUFFER_TOO_SMALL else Status.OK

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = outcome a ∧
  if status = 0 then
    (∀ i, i < words a → HoldsU64 f (cell a i) (field a i)) ∧
    (∀ q, ¬touched a (words a) q → f q = m q)
  else f = m

def spec : Spec Args where
  name := "lantern_node_layout"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Writable a
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => need a ≤ a.extent
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ hs h
  have hle : need a ≤ a.extent := hs
  have eq : status = outcome a := h.1
  rw [eq,outcome,ite_eq_right (Nat.not_lt.mpr hle)]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeLayout
