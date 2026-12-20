import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Domain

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
set_option maxHeartbeats 5000000

abbrev storePair (x y : Nat) (reg : Reg) (off : BitVec 64) : Instr :=
  .stp .W64 (r x) (r y) (.Offset reg off)

theorem pairStoreStep (pg : Program) (s : State) (x y : Nat) (reg : Reg) (off : BitVec 64)
    (al : checkAddrSPAligned s (.Offset reg off) = true)
    (first : s.mem.canWrite (s.readReg64 reg + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 reg + off + 8#64) 8 = true) :
    pg.evalInst (storePair x y reg off) s =
      (s.setMem ((s.mem.write64 (s.readReg64 reg + off) (get s x)).write64
        (s.readReg64 reg + off + 8#64) (get s y))).advancePC := by
  have loc : evalAddrMode s (.Offset reg off) = (s.readReg64 reg + off,none) := rfl
  simp only [Program.evalInst,execInstWithSvc,execStp,al,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,loc,MemWidth.bytes,first,second,Bool.and_self,Memory.writeSized]

theorem storeBoth (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (x y : Nat) (reg : Reg) (off : Nat)
    (op : inst e i = storePair x y reg (addr off))
    (al : checkAddrSPAligned s (.Offset reg (addr off)) = true)
    (ptr : s.readReg64 reg + addr off = addr p)
    (lo : frame e ≤ p) (up : p+16 ≤ frame e+336)
    {l k : Nat} (lt : l < 2^64) (kt : k < 2^64)
    (xs : get s x = addr l) (ys : get s y = addr k) :
    ∃ (t : State) (b : Lantern.Reference.Memory), Ready e (i+1) t ∧
      Segment e s t [ev e i (wr p 8 ++ wr (p+8) 8)] ∧
      Stored s.mem.read8 b p 8 l ∧ Stored b t.mem.read8 (p+8) 8 k ∧
      (∀ j, get t j = get s j) ∧ t.sp = s.sp := by
  have next : s.readReg64 reg + addr off + 8#64 = addr (p+8) := by
    rw [ptr];exact (BitVec.ofNat_add ..).symm
  have cpu := pairStoreStep e.env.prog s x y reg (addr off) al
    (by rw [ptr];exact frameWrite ha h lo (by omega))
    (by rw [next];exact frameWrite ha h (by omega) (by omega))
  rw [next,ptr,xs,ys] at cpu
  have fit₁ : Fits p 8 := stackFit ha lo (by omega)
  have fit₂ : Fits (p+8) 8 := stackFit ha (by omega) (by omega)
  let b := s.mem.write64 (addr p) (addr l)
  let c := b.write64 (addr (p+8)) (addr k)
  have st := stableWrite h.stable fit₁ (frameSafe ha lo (by omega)) (addr l)
  have st' : Stable e.env c := stableWrite st fit₂ (frameSafe ha (by omega) (by omega)) (addr k)
  refine ⟨(s.setMem c).advancePC,b.read8,⟨forward (s := s.setMem c) h.pc,h.running,st'⟩,
    one ha h hi op rfl rfl cpu ?_,⟨(readLE_write64 s.mem _ (addr l) fit₁).trans
      (Nat.mod_eq_of_lt lt),read8_write64_outside _ _ fit₁ _⟩,
    ⟨(readLE_write64 b _ (addr k) fit₂).trans (Nat.mod_eq_of_lt kt),
      read8_write64_outside _ _ fit₂ _⟩,fun _ => rfl,rfl⟩
  change Event.mk s.pc s.sp [⟨true,s.readReg64 reg+addr off,8⟩,
    ⟨true,s.readReg64 reg+addr off+8#64,8⟩] none = _
  rw [h.pc,sp,next,ptr];rfl


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
