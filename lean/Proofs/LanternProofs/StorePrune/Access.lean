import LanternProofs.StorePrune.Execution

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
structure Read (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  inside : ∀ q, Within p 8 q → Readable a q

structure Write (a : Args) (p : Nat) : Prop extends Read a p where
  valid : ∀ q, Within p 8 q → Writable a q

theorem headerRead (he : Entry m a) (hp : p + 8 ≤ fixed) (al : p%8 = 0) :
    Read a (a.store+p) := by
  have sz := extent he
  have align := he.storeAligned
  rw [show fixed = 2224 by rfl] at hp
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq;left;unfold Within at *;omega

theorem scratchRead (he : Entry m a) : Read a a.scratch := by
  have fit := he.scratchFit
  have low := he.header
  exact ⟨by unfold Fits at *;omega,he.scratchAligned,fun _ hq => .inr (.inl hq)⟩

theorem nodeRead (he : Entry m a) (hi : i < a.blocks) (hp : p+8 ≤ stride a.preset) (al : p%8 = 0) :
    Read a (row a i+p) := by
  obtain ⟨fit,ha,inside⟩ := rowWord he hi hp al
  exact ⟨fit,ha,fun q hq => .inl (inside q hq)⟩

theorem cellWrite (he : Entry m a) (ok : required a ≤ a.room) (hi : i < a.blocks) :
    Write a (cell a i) := by
  obtain ⟨fit,ha,inside⟩ := tableWord he ok hi
  exact ⟨⟨fit,ha,fun q hq => .inr (.inr ⟨ok,inside q hq⟩)⟩,fun q hq => ⟨ok,.inr (inside q hq)⟩⟩

theorem countWrite (he : Entry m a) (ok : required a ≤ a.room) : Write a (a.store+272) :=
  ⟨headerRead he (by decide) (by decide),fun _ hq => ⟨ok,.inl (.inl hq)⟩⟩

theorem voterWrite (he : Entry m a) (ok : required a ≤ a.room) (hi : i < a.validators) :
    Write a (voter a i+8) := by
  have sz := extent he
  have bd := voterBounds he hi
  refine ⟨⟨bd.2.2.2,bd.2.2.1,?_⟩,fun _ hq => ⟨ok,.inl (.inr (.inr ⟨i,hi,hq⟩))⟩⟩
  intro q hq;left;unfold Within at *;omega

theorem nodeWrite (he : Entry m a) (ok : required a ≤ a.room) (hi : i < a.blocks)
    (hp : p+8 ≤ stride a.preset) (al : p%8 = 0) : Write a (row a i+p) := by
  refine ⟨nodeRead he hi hp al,?_⟩
  intro q hq
  refine ⟨ok,.inl (.inr (.inl ?_))⟩
  have bd := rowBounds he hi
  unfold row at bd hq
  unfold Within at *
  omega

theorem Unchanged.header (h : Unchanged m b a) (he : Entry m a) (hp : p+8 ≤ fixed) :
    u64At b (a.store+p) = u64At m (a.store+p) := by
  have sz := extent he
  rw [show fixed = 2224 by rfl] at hp
  apply wordEq (by unfold Fits;omega)
  intro q hq
  apply h;left;unfold Within at *;omega

theorem Unchanged.room (h : Unchanged m b a) (he : Entry m a) : u64At b a.scratch = a.room := by
  have hd := he.header
  rw [← he.capacity]
  apply wordEq (scratchRead he).fit
  intro q hq;apply h;right;unfold Within at *;omega

theorem Unchanged.node (h : Unchanged m b a) (he : Entry m a) (hi : i < a.blocks)
    (hp : p+8 ≤ stride a.preset) (al : p%8 = 0) :
    u64At b (row a i+p) = u64At m (row a i+p) :=
  wordEq (rowWord he hi hp al).1 (fun q hq => h q (.inl ((rowWord he hi hp al).2.2 q hq)))

theorem asNat (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

theorem addrEq (hx : x < 2^64) (hp : p < 2^64) : addr x = addr p ↔ x = p := by
  exact ⟨fun eq => by rw [← asNat hx,← asNat hp];exact congrArg BitVec.toNat eq,
    fun eq => congrArg addr eq⟩

theorem needSum (a : Args) : addr (8*a.blocks) + 1048600 = addr (required a) := by
  rw [← show addr 1048600 = 1048600 from rfl,← BitVec.ofNat_add]
  unfold required
  exact congrArg addr (by omega)

theorem prod8 (x : Nat) : addr x <<< (3 : Nat) = addr (8*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mul_mod,
    Nat.mul_comm 8]

end Lantern.Reference.StorePrune
