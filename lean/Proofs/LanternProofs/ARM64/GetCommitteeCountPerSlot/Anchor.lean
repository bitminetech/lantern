import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.PrepareOps

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

structure Anchor (e : Setup) (a : Args) (s : State) : Prop where
  sp : s.sp = addr (frame e)
  state : get s 19 = addr a.state
  ep : get s 20 = addr a.epoch
  cache : get s 24 = addr a.cache
  out : get s 22 = addr a.out
  k18 : get s 18 = get e.state 18

theorem Anchor.next (h : Anchor e a s) (r : Preserved e s t) : Anchor e a t :=
  ⟨r.sp,
    (r.keep 19 (by decide) (by decide)).trans h.state,
    (r.keep 20 (by decide) (by decide)).trans h.ep,
    (r.keep 24 (by decide) (by decide)).trans h.cache,
    (r.keep 22 (by decide) (by decide)).trans h.out,
    (r.x18).trans h.k18⟩

theorem Saved.trans {b₀ : State} (h : Saved e s t) (k : Saved e t b₀) : Saved e s b₀ :=
  fun j hj => (k j hj).trans (h j hj)

theorem Saved.refl (e : Setup) (s : State) : Saved e s s := fun _ _ => rfl

theorem prod8 (x : Nat) : addr x <<< (3 : Nat) = addr (8*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mul_mod,
    Nat.mul_comm 8]

theorem strideResult (a : Args) : addr a.capacity * 8 + 152 = addr (stride a) := by
  unfold stride
  rw [Nat.mul_comm 8,Nat.add_comm 152,addr,addr,BitVec.ofNat_add,BitVec.ofNat_mul];rfl

theorem strideShift (a : Args) : (addr a.capacity <<< (3 : Nat)) + 152 = addr (stride a) := by
  rw [prod8,← show addr 152 = 152 from rfl,← BitVec.ofNat_add]
  unfold stride
  apply congrArg addr;omega


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
