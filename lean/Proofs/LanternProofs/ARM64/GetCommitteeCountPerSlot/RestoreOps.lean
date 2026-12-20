import LanternProofs.ARM64.ChurnUpdate.Steps
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.EnterArgs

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

abbrev restorePC (e : Setup) (bad : Bool) (k : Nat) :=
  (if bad then shortPC e + 1 else pos e 18) + k

def pairLoad (x y : Nat) (off : BitVec 64) :=
  Instr.ldp .W64 false (r x) (r y) (.Offset .sp off)

theorem slotValue (s : State) (sec : Secured e s) (hj : j < 12) :
    s.mem.read64 (addr (slot e j)) = savedWord e j := by
  rw [wordRead,sec _ hj,addr,BitVec.ofNat_toNat];rfl

theorem restorePair (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (sec : Secured e s) (lt : j+1 < 12)
    (x y : Nat) (xs : x < 31) (ys : y < 31) (ne : x ≠ y)
    (ins : inst e i = pairLoad x y (addr (8*j))) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd (slot e j) 8 ++ rd (slot e (j+1)) 8)] ∧
      get t x = savedWord e j ∧ get t y = savedWord e (j+1) ∧
      (∀ k, k < 31 → k ≠ x → k ≠ y → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have loc : s.sp + addr (8*j) = addr (slot e j) := by rw [sp,← BitVec.ofNat_add];rfl
  have more : s.sp + addr (8*j) + 8#64 = addr (slot e (j+1)) := by
    rw [loc,show slot e (j+1) = slot e j+8 by unfold slot;omega];exact (BitVec.ofNat_add ..).symm
  have ra := stackRead (p := slot e j) ha h (by unfold slot;omega) (by unfold slot;omega)
  have rb := stackRead (p := slot e (j+1)) ha h (by unfold slot;omega) (by unfold slot;omega)
  have act : e.env.prog.evalInst (pairLoad x y (addr (8*j))) s =
      (put (put s x (savedWord e j)) y (savedWord e (j+1))).advancePC := by
    have al := inFrameAligned ha sp
    have next := more
    rw [loc] at next
    simp [Program.evalInst,pairLoad,execInstWithSvc,execLdp,checkAddrSPAligned,checkRegSPAligned,
      evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,argReg,put,
      al,State.readReg64,next,loc,ra,rb,slotValue s sec lt,slotValue s sec (by omega : j < 12)]
  have distinct (k l : Nat) (hk : k < 31) (hl : l < 31) (hne : k ≠ l) :
      BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l := by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  refine ⟨_,⟨forward (s := put (put s x _) y _) h.pc,h.running,h.stable⟩,
    one ha h hi ins rfl rfl act ?_,?_,?_,?_,rfl,rfl⟩
  · change Event.mk s.pc s.sp [⟨false,s.sp+addr (8*j),8⟩,⟨false,s.sp+addr (8*j)+8#64,8⟩] none = _
    rw [h.pc,more,loc,sp];rfl
  · rw [getNext,getPutOther _ _ _ _ (distinct x y xs ys ne),getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · rw [getNext,getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · intro k hk dx dy
    rw [getNext,getPutOther _ _ _ _ (distinct k y hk ys dy),getPutOther _ _ _ _ (distinct k x hk xs dx)]

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
