import LanternProofs.ARM64.SeenIndex.Store
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Store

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


open Lantern.ARM64.SeenIndex (canWrite4_of_canWrite1 indexWrite)
private theorem perm_write32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write32, perm_write8]

private theorem isLazyFree_write32_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write32]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))


theorem domainWrite (ha : Admitted e m a) (h : Ready e i s)
    (hi : i < length e.pr / 4) (sp : s.sp = addr (frame e))
    (op : inst e i = .str .W32 (r 9) (.Offset (r 2) 32))
    (dst : get s 2 = addr (area e)) (val : get s 9 = addr 1) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (area e+32) 4)] ∧
      Stored s.mem.read8 t.mem.read8 (area e+32) 4 1 ∧
      (∀ j, get t j = get s j) ∧ t.sp = s.sp := by
  have fit : Fits (area e+32) 4 := stackFit ha (by unfold area;omega) (by unfold area;omega)
  have safe := frameSafe (p := area e+32) (n := 4) ha (by unfold area;omega) (by unfold area;omega)
  have ptr : get s 2 + 32#64 = addr (area e+32) := by rw [dst];exact (BitVec.ofNat_add ..).symm
  have can : s.mem.canWrite (get s 2 + 32#64) 4 = true := by
    rw [ptr]
    apply canWrite4_of_canWrite1
    intro j hj
    exact h.stable.write (ha.entry.stackPerm _ (stacked ha (p := area e+32) (n := 4)
      (by unfold area;omega) (by unfold area;omega) _ (Lantern.ARM64.ForkDataRoot.byteIn fit hj))).2
  let b := s.mem.write32 (addr (area e+32)) ((addr 1).setWidth 32)
  have w := indexWrite s.mem _ 1 fit (by decide)
  have stable : Stable e.env b :=
    ⟨fun q im => (w.frame q (fun z => safe q z im)).trans (h.stable.unchanged q im),
      fun q => (perm_write32 _ _ q _).trans (h.stable.perm q),
      fun q hz => isLazyFree_write32_false _ _ q _ (h.stable.lazy q hz)⟩
  have cpu : e.env.prog.evalInst (.str .W32 (r 9) (.Offset (r 2) 32)) s = (s.setMem b).advancePC := by
    have eq : b = s.mem.write32 (get s 2 + 32#64) ((get s 9).setWidth 32) := by rw [val,ptr]
    rw [eq]
    change s.mem.canWrite (s.readReg64 (.gpr 2#5) + 32#64) 4 = true at can
    simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
      evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,can];rfl
  exact ⟨_,⟨forward (s := s.setMem b) h.pc,h.running,stable⟩,
    one ha h hi op rfl rfl cpu (Event.mk.injEq .. |>.mpr
      ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk true p 4]) ptr,rfl⟩),
    ⟨w.value,w.frame⟩,fun _ => rfl,rfl⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
