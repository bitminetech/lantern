import LanternReference.StoreSize

/-! The StoreRoom capacity calculation is the one used by lantern_store_size.
Resizing relocates the live blocks and validators independently, preserving
every byte of each old entry, including the preset-dependent PTC votes. -/
namespace Lantern.Reference.StoreCopy

open Lantern.Models Lantern.Contract
open StoreSize (nodeStride validatorStride fixedBytes checkedSize exactSize)

structure Args where
  preset : Preset
  store : Nat
  room : Nat
  out : Nat
  size : Nat
  capacity : Nat
  nodes : Nat
  validators : Nat
  blocks : Nat
  count : Nat
  blockOffset : Nat
  validatorOffset : Nat

def argsList (a : Args) := [a.store,a.room,a.out]

def allocated (a : Args) := a.nodes * nodeStride a.preset
def start (a : Args) := allocated a + fixedBytes
def need (a : Args) := exactSize a.preset a.nodes a.validators
def live (a : Args) := a.blocks * nodeStride a.preset
def used (a : Args) := a.count * validatorStride
def cell (a : Args) (i : Nat) := a.out + start a + i * validatorStride
def blocksAt (a : Args) := a.store + a.blockOffset
def votesAt (a : Args) := a.store + a.validatorOffset
def sufficient (a : Args) :=
  a.blocks ≤ a.nodes ∧ a.count ≤ a.validators ∧ need a ≤ a.capacity

instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.size
  roomFit : Fits a.room 16
  outFit : Fits a.out a.capacity
  storeAligned : a.store%8 = 0
  roomAligned : a.room%8 = 0
  outAligned : a.out%8 = 0
  apart : Apart a.store a.size a.out a.capacity
  roomApart : Apart a.room 16 a.out a.capacity
  header : 8 ≤ a.capacity
  first : fixedBytes ≤ a.blockOffset
  second : a.blockOffset + live a ≤ a.validatorOffset
  endPos : a.validatorOffset + used a ≤ a.size
  firstAligned : a.blockOffset%8 = 0
  secondAligned : a.validatorOffset%8 = 0
  size : u64At m a.store = a.size
  capacity : u64At m a.out = a.capacity
  nodes : u64At m a.room = a.nodes
  validators : u64At m (a.room+8) = a.validators
  blockOffset : u64At m (a.store+264) = a.blockOffset
  blocks : u64At m (a.store+272) = a.blocks
  validatorOffset : u64At m (a.store+280) = a.validatorOffset
  count : u64At m (a.store+288) = a.count

def Readable (a : Args) (p : Address) :=
  Within a.store a.size p ∨ Within a.room 16 p ∨ Within a.out 8 p

def Writable (a : Args) (p : Address) :=
  sufficient a ∧ (Within (a.out+8) (fixedBytes-8+live a) p ∨
    Within (a.out+start a) (a.validators*validatorStride) p)

def Copied (m b : Memory) (src dst n : Nat) :=
  ∀ i, i < n → b (addr (dst+i)) = m (addr (src+i))

def Blank (b : Memory) (p : Nat) :=
  u64At b p = 0 ∧ u64At b (p+8) = 2^64-1 ∧ u64At b (p+16) = 0 ∧ u64At b (p+24) = 0

def Resized (m : Memory) (a : Args) (b : Memory) :=
  u64At b a.out = a.capacity ∧
  Copied m b (a.store+8) (a.out+8) 256 ∧
  u64At b (a.out+264) = fixedBytes ∧ u64At b (a.out+272) = a.blocks ∧
  u64At b (a.out+280) = start a ∧ u64At b (a.out+288) = a.validators ∧
  Copied m b (a.store+296) (a.out+296) (fixedBytes-296) ∧
  Copied m b (blocksAt a) (a.out+fixedBytes) (live a) ∧
  Copied m b (votesAt a) (cell a 0) (used a) ∧
  ∀ i, a.count ≤ i → i < a.validators → Blank b (cell a i)

def FitsRoom (a : Args) :=
  a.blocks ≤ a.nodes ∧ a.count ≤ a.validators ∧
    match checkedSize a.preset (UInt64.ofNat a.nodes) (UInt64.ofNat a.validators) with
    | .ok n => n.toNat ≤ a.capacity
    | .error _ => False

theorem fitsRoom_iff {m : Memory} {a : Args} (he : Entry m a) :
    FitsRoom a ↔ sufficient a := by
  have nodes : a.nodes < 2^64 := he.nodes ▸ StoreSize.u64At_lt m a.room
  have vals : a.validators < 2^64 := he.validators ▸ StoreSize.u64At_lt m (a.room+8)
  have cap : a.capacity < 2^64 := he.capacity ▸ StoreSize.u64At_lt m a.out
  unfold FitsRoom sufficient need
  rw [StoreSize.checkedSize_eq,UInt64.toNat_ofNat',UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt nodes,Nat.mod_eq_of_lt vals]
  by_cases h : exactSize a.preset a.nodes a.validators < 2^64
  · simp only [ite_eq_left h,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]
  · have small : ¬exactSize a.preset a.nodes a.validators ≤ a.capacity := by omega
    simp [h,small]

def Result (m : Memory) (a : Args) (st : Nat) (b : Memory) :=
  (FitsRoom a ↔ sufficient a) ∧
    if sufficient a then st = Status.OK ∧ Resized m a b
    else st = 1 ∧ b = m

def spec : Spec Args where
  name := "lantern_store_copy"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := Result
  sufficient := fun _ a => sufficient a
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st b _ en h
  change sufficient a at en
  have result := (show Result m a st b from h).2
  rw [ite_eq_left en] at result
  rw [result.1]
  decide

end Lantern.Reference.StoreCopy
