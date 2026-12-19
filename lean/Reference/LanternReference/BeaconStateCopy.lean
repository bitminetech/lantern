import LanternReference.StateCopySize

/-! Relocate a portable state using the ETHLIB preset and the checked layout
of StateCopySize. Offsets move, counts do not. Only live entry bytes belong
to a part, including the size words of nested values. -/
namespace Lantern.Reference.BeaconStateCopy

open Lantern.Models Lantern.Contract
open StateCopySize (Part required tableBytes)

structure Args extends plan : StateCopySize.Args where
  capacity : Nat

def argsList (a : Args) := [a.state,a.room,a.size]
abbrev Args.out (a : Args) := a.size

structure Entry (m : Memory) (a : Args) : Prop where
  layout : StateCopySize.Entry m a.plan
  header : 8 ≤ a.capacity
  capacity : u64At m a.out = a.capacity
  outFit : Fits a.out a.capacity
  apartState : Apart a.out a.capacity a.state a.extent
  apartRoom : Apart a.out a.capacity a.room 80
  apartTable : Apart a.out a.capacity a.table (tableBytes a.parts)

def Readable (a : Args) (p : Address) :=
  StateCopySize.Readable a.plan p ∨ Within a.out 8 p

def Writable (a : Args) (p : Address) :=
  Within (a.out+8) (a.capacity-8) p

def Copied (m b : Memory) (src dst n : Nat) :=
  ∀ j, j < n → b (addr (dst+j)) = m (addr (src+j))

def Relocated (m b : Memory) (a : Args) (pos : Nat) : List Part → Prop
  | [] => True
  | z::rs => u64At b (a.out+z.row.field) = pos ∧
    Copied m b (a.state+z.offset) (a.out+pos) z.used ∧
    Relocated m b a (pos+z.space) rs

def Outside (rs : List Part) (j : Nat) :=
  ∀ z ∈ rs, j < z.row.field ∨ z.row.field+8 ≤ j

def Complete (m b : Memory) (a : Args) :=
  (∀ j, 8 ≤ j → j < a.fixed → Outside a.parts j →
     b (addr (a.out+j)) = m (addr (a.state+j))) ∧
  Relocated m b a a.fixed a.parts

def status (need capacity : Nat) :=
  if 2^64 ≤ need then Status.INVALID_OVERFLOW else
  if capacity < need then 1 else Status.OK

def result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  st = status a.need a.capacity ∧ u64At b a.out = a.capacity ∧
  (a.need ≤ a.capacity → Complete m b a)

def spec : Spec Args where
  name := "lantern_beacon_state_copy"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => a.need ≤ a.capacity
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ en h
  change a.need ≤ a.capacity at en
  rw [(show result m a st b from h).1,status,ite_eq_right (Nat.not_lt.mpr en)]
  split <;> decide

end Lantern.Reference.BeaconStateCopy
