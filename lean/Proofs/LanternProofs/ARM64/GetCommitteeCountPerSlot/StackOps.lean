import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Snapshot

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

theorem spAlign (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (15#64 : BitVec 64).toNat = 2^4-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,h];rfl

theorem inFrameAligned (ha : Admitted e m a) (sp : s.sp = addr (frame e)) : s.spAligned = true := by
  apply spAlign
  have fit := frameFit ha
  rw [sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : frame e < 2^64)]
  exact frameAligned ha

private theorem exec_stp_pre_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + off)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp off) = (s.sp + off, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]


def firstLog (e : Setup) : Event :=
  ⟨atPC e 0,addr (top e),wr (slot e 0) 8 ++ wr (slot e 1) 8,none⟩

theorem startFrame (ha : Admitted e m a) :
    ∃ t, Ready e 1 t ∧ Segment e e.state t [firstLog e] ∧
      Snapshot e m t.mem.read8 0 2 ∧ t.sp = addr (frame e) ∧
      ∀ k, get t k = get e.state k := by
  have h := Ready.initial ha
  have loc : e.state.sp + (-336#64) = addr (slot e 0) := by
    rw [returnTop ha,addr,BitVec.ofNat_add]
    change _ = BitVec.ofNat 64 (frame e)
    bv_omega
  have nxt : e.state.sp + (-336#64) + 8#64 = addr (slot e 1) := by
    rw [loc];exact (BitVec.ofNat_add ..).symm
  have op : inst e 0 = .stp .W64 (r 29) (r 30) (.PreIndex .sp (-336)) := by
    unfold inst;cases e.pr <;> rfl
  have ok := exec_stp_pre_29_30 e.env.prog.svc e.state (-336#64) (spAlign ha.entry.spAligned)
    (by rw [loc];exact frameWrite ha h (by unfold slot;omega) (by unfold slot;omega))
    (by rw [nxt];exact frameWrite ha h (by unfold slot;omega) (by unfold slot;omega))
  rw [nxt,loc] at ok
  let b := e.state.mem.write64 (addr (slot e 0)) (savedWord e 0)
  let c := b.write64 (addr (slot e 1)) (savedWord e 1)
  let t := ((e.state.setMem c).writeReg64 .sp (addr (frame e))).advancePC
  have f0 := slotFit (j := 0) ha (by decide)
  have f1 := slotFit (j := 1) ha (by decide)
  have w0 : Stored e.state.mem.read8 b.read8 (slot e 0) 8 (savedWord e 0).toNat :=
    ⟨readLE_write64 _ _ _ f0,read8_write64_outside _ _ f0 _⟩
  have w1 : Stored b.read8 c.read8 (slot e 1) 8 (savedWord e 1).toNat :=
    ⟨readLE_write64 _ _ _ f1,read8_write64_outside _ _ f1 _⟩
  have snap : Snapshot e m e.state.mem.read8 0 0 :=
    ⟨fun p _ => ha.entry.memory p,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have st0 := stableWrite h.stable f0 (frameSafe ha (by unfold slot;omega) (by unfold slot;omega)) (savedWord e 0)
  have st1 := stableWrite st0 f1 (frameSafe ha (by unfold slot;omega) (by unfold slot;omega)) (savedWord e 1)
  refine ⟨t,⟨forward (s := (e.state.setMem c).writeReg64 .sp (addr (frame e))) h.pc,h.running,st1⟩,
    one ha h (by cases e.pr <;> decide) op rfl rfl (t := t) ok ?_,
    (snap.add ha w0 (by decide)).add ha w1 (by decide),rfl,fun _ => rfl⟩
  change Event.mk e.state.pc e.state.sp [⟨true,e.state.sp + (-336#64),8⟩,
    ⟨true,e.state.sp + (-336#64) + 8#64,8⟩] none = _
  rw [nxt,loc,h.pc]
  unfold firstLog top addr
  rw [BitVec.ofNat_toNat];rfl


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
