import LanternProofs.GetCommitteeCountPerSlot.Draft
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Lookup
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Trip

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


theorem stackFit (ha : Admitted e m a) (_lo : frame e ≤ p) (hi : p+n ≤ frame e+336) : Fits p n := by
  have := frameFit ha
  unfold Fits at *;omega

theorem stacked (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → stack e.env z := by
  intro z hz
  apply inFrame ha
  unfold Within at *;omega

theorem frameSafe (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+336) :
    ∀ z, Within p n z → ¬image e.env z :=
  fun z hz => (ha.entry.stackApart z (stacked ha lo hi z hz)).1

theorem retain (ha : Admitted e m a) {v : Nat} {b : Lantern.Reference.Memory}
    (prev : Before (stack e.env) m b)
    (sv : SameBytes s.mem.read8 b (frame e+0) 96) (w : Stored b t.mem.read8 p n v)
    (lo : area e ≤ p) (hi : p+n ≤ area e+240) :
    Before (stack e.env) m t.mem.read8 ∧ Saved e s t := by
  have sz := frameFit ha
  have unchanged := w.kept (i := frame e+0) (j := 96) (by unfold Fits at *;omega)
    (by unfold area at lo hi;unfold Apart;omega)
  refine ⟨w.before prev (stacked ha (by unfold area at lo;omega) (by unfold area at hi;omega)),
    fun j hj => (unchanged j hj).trans (sv j hj)⟩

private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl





theorem frameWrite (ha : Admitted e m a) (h : Ready e i s)
    (lo : frame e ≤ p) (hi : p+8 ≤ frame e+336) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
    (ha.entry.stackPerm _ (stacked ha lo hi _ (Lantern.ARM64.ForkDataRoot.byteIn (stackFit ha lo hi) hj))).2)

theorem dataWrite (ha : Admitted e m a) (h : Ready e i s) (hi : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (fit : Fits p 8) (can : s.mem.canWrite (addr p) 8 = true)
    (safe : ∀ z, Within p 8 z → ¬image e.env z)
    (src dest off : Nat) (op : inst e i = store src dest (addr off))
    (eq : get s dest + addr off = addr p) {v : Nat} (valid : v < 2^64)
    (val : (if src = 31 then 0 else get s src) = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 8)] ∧
      Stored s.mem.read8 t.mem.read8 p 8 v ∧ (∀ j, get t j = get s j) ∧ t.sp = s.sp := by
  let b := s.mem.write64 (addr p) (addr v)
  have stable := stableWrite h.stable fit safe (addr v)
  have cpu := storeStep e.env.prog s src dest (addr off) (eq.symm ▸ can)
  rw [eq,val] at cpu
  have obs : event (store src dest (addr off)) s = ev e i (wr p 8) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) eq,rfl⟩
  exact ⟨(s.setMem b).advancePC,⟨forward (s := s.setMem b) h.pc,h.running,stable⟩,
    one ha h hi op rfl rfl cpu obs,⟨(readLE_write64 s.mem _ (addr v) fit).trans
      (Nat.mod_eq_of_lt valid),read8_write64_outside s.mem p fit (addr v)⟩,fun _ => rfl,rfl⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
