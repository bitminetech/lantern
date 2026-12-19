import LanternReference.StoreCopy
import LanternProofs.ForkDataRoot
import LanternProofs.GetBuilderWithdrawals

namespace Lantern.Proofs.StoreCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Reference.StoreSize (nodeStride validatorStride fixedBytes)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  rd : ∀ q, Within p 8 q → Readable a q

structure Sink (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q


theorem bounds (he : Entry m a) :
    a.store+a.size ≤ 2^64 ∧ a.room+16 ≤ 2^64 ∧ a.out+a.capacity ≤ 2^64 ∧
    a.store%8 = 0 ∧ a.room%8 = 0 ∧ a.out%8 = 0 ∧ a.blockOffset%8 = 0 ∧
    a.validatorOffset%8 = 0 ∧ 8 ≤ a.capacity ∧ 2224 ≤ a.blockOffset ∧
    a.blockOffset + live a ≤ a.validatorOffset ∧ a.validatorOffset + used a ≤ a.size ∧
    a.capacity < 2^64 ∧ a.nodes < 2^64 ∧ a.validators < 2^64 ∧
    a.blocks < 2^64 ∧ a.count < 2^64 ∧ a.size < 2^64 :=
  ⟨he.storeFit,he.roomFit,he.outFit,he.storeAligned,he.roomAligned,he.outAligned,
    he.firstAligned,he.secondAligned,he.header,he.first,he.second,he.endPos,
    he.capacity ▸ StoreSize.u64At_lt m _,he.nodes ▸ StoreSize.u64At_lt m _,
    he.validators ▸ StoreSize.u64At_lt m _,he.blocks ▸ StoreSize.u64At_lt m _,
    he.count ▸ StoreSize.u64At_lt m _,he.size ▸ StoreSize.u64At_lt m _⟩

theorem sizes (a : Args) :
    start a = allocated a + 2224 ∧ need a = start a + a.validators*32 ∧
    live a%8 = 0 ∧ start a%8 = 0 ∧ used a = a.count*32 := by
  have stride : nodeStride a.preset % 8 = 0 := by cases a.preset <;> decide
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · unfold need start allocated StoreSize.exactSize validatorStride;omega
  · simp [live,Nat.mul_mod,stride]
  · have h : allocated a%8 = 0 := by simp [allocated,Nat.mul_mod,stride]
    change (allocated a + 2224)%8 = 0;omega

theorem enough (en : sufficient a) :
    a.blocks ≤ a.nodes ∧ a.count ≤ a.validators ∧
    2224 + live a ≤ start a ∧ start a + a.validators*32 ≤ a.capacity := by
  have := sizes a
  have le : live a ≤ allocated a := Nat.mul_le_mul_right _ en.1
  unfold sufficient at en
  omega

def slots (a : Args) := (a.capacity - start a) / 32

theorem tests (he : Entry m a) :
    sufficient a ↔ a.blocks ≤ a.nodes ∧ a.count ≤ a.validators ∧
      allocated a < 2^64 ∧ start a < 2^64 ∧ start a ≤ a.capacity ∧ a.validators ≤ slots a := by
  have := bounds he
  have := sizes a
  unfold sufficient slots;omega

theorem storeSpan (he : Entry m a) {off : Nat} (hi : off+8 ≤ 2224) (al : off%8 = 0) :
    Input a (a.store+off) := by
  have := bounds he
  refine ⟨by unfold Fits;omega,by omega,fun _ h => .inl ?_⟩
  unfold Within at *;omega

theorem roomSpan (he : Entry m a) : Input a a.room ∧ Input a (a.room+8) := by
  have := bounds he
  constructor <;> refine ⟨by unfold Fits;omega,by omega,fun _ h => .inr (.inl ?_)⟩ <;>
    unfold Within at * <;> omega

theorem headerSpan (he : Entry m a) : Input a a.out := by
  have := bounds he
  exact ⟨by unfold Fits;omega,he.outAligned,fun _ h => .inr (.inr h)⟩

theorem outSpan (he : Entry m a) (en : sufficient a) {off : Nat}
    (lo : 8 ≤ off) (hi : off+8 ≤ 2224) (al : off%8 = 0) : Sink a (a.out+off) := by
  have := bounds he
  have := enough en
  refine ⟨by unfold Fits;omega,by omega,fun _ h => ⟨en,.inl ?_⟩⟩
  change Within (a.out+8) (2216+live a) _
  unfold Within at *;omega

theorem cellSpan (he : Entry m a) (en : sufficient a) (hi : i < a.validators)
    {off : Nat} (endPos : off+8 ≤ 32) (al : off%8 = 0) : Sink a (cell a i+off) := by
  have := bounds he
  have := enough en
  have := sizes a
  unfold cell
  simp only [show validatorStride = 32 from rfl]
  refine ⟨by unfold Fits;omega,by omega,fun _ h => ⟨en,.inr ?_⟩⟩
  change Within (a.out+start a) (a.validators*32) _
  unfold Within at *;omega

structure Region where
  src : Nat
  dst : Nat
  len : Nat

def header (a : Args) : Region := ⟨a.store+8,a.out+8,2216⟩
def nodes (a : Args) : Region := ⟨blocksAt a,a.out+2224,live a⟩
def votes (a : Args) : Region := ⟨votesAt a,a.out+start a,used a⟩

structure Valid (a : Args) (r : Region) : Prop where
  lo : a.store ≤ r.src
  hi : r.src+r.len ≤ a.store+a.size
  dest : a.out+8 ≤ r.dst
  last : r.dst+r.len ≤ a.out+a.capacity
  srcAligned : r.src%8 = 0
  dstAligned : r.dst%8 = 0
  length : r.len%8 = 0
  wr : ∀ q, Within r.dst r.len q → Writable a q

theorem regions (he : Entry m a) (en : sufficient a) :
    Valid a (header a) ∧ Valid a (nodes a) ∧ Valid a (votes a) := by
  have := bounds he
  have := enough en
  have := sizes a
  refine ⟨?_,?_,?_⟩ <;> constructor <;>
    simp only [header,nodes,votes,blocksAt,votesAt] <;> try omega
  · intro q h
    refine ⟨en,.inl ?_⟩
    change Within (a.out+8) (2216+live a) _
    unfold Within at *;omega
  · intro q h
    refine ⟨en,.inl ?_⟩
    change Within (a.out+8) (2216+live a) _
    unfold Within at *;omega
  · intro q h
    refine ⟨en,.inr ?_⟩
    change Within (a.out+start a) (a.validators*32) _
    unfold Within at *;omega

variable {r : Region}
theorem Valid.fits (he : Entry m a) (v : Valid a r) :
    Fits r.src r.len ∧ Fits r.dst r.len ∧ r.len < 2^64 := by
  have := bounds he
  have := v.hi
  have := v.dest
  have := v.last
  unfold Fits;omega

theorem Valid.input (he : Entry m a) (v : Valid a r) (hi : i+8 ≤ r.len) (al : i%8 = 0) :
    Input a (r.src+i) := by
  have := bounds he
  have := v.lo
  have := v.hi
  have := v.srcAligned
  refine ⟨by unfold Fits;omega,by omega,fun _ h => .inl ?_⟩
  unfold Within at *;omega

theorem Valid.sink (he : Entry m a) (v : Valid a r) (hi : i+8 ≤ r.len) (al : i%8 = 0) :
    Sink a (r.dst+i) := by
  have := bounds he
  have := v.last
  have := v.dstAligned
  refine ⟨by unfold Fits;omega,by omega,fun q h => v.wr q ?_⟩
  unfold Within at *;omega

end Lantern.Proofs.StoreCopy
