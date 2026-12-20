import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.PrepareOps

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

structure Anchor (e : Setup) (a : Args) (s : Cpu) : Prop where
  sp : s.regs.get .rsp = addr (frame e)
  state : s.regs.get .rbx = addr a.state
  ep : s.regs.get .rbp = addr a.epoch
  cache : s.regs.get .r15 = addr a.cache
  out : s.regs.get .r13 = addr a.out

theorem Anchor.next (h : Anchor e a s) (r : Preserved e s t) : Anchor e a t :=
  ⟨r.sp,
    (r.keep .rbx (by simp [sysvCalleeSaved])).trans h.state,
    (r.keep .rbp (by simp [sysvCalleeSaved])).trans h.ep,
    (r.keep .r15 (by simp [sysvCalleeSaved])).trans h.cache,
    (r.keep .r13 (by simp [sysvCalleeSaved])).trans h.out⟩

theorem Saved.trans {b₀ : Cpu} (h : Saved e s t) (k : Saved e t b₀) : Saved e s b₀ :=
  fun j hj => (k j hj).trans (h j hj)

theorem Saved.refl (e : Setup) (s : Cpu) : Saved e s s := fun _ _ => rfl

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


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
