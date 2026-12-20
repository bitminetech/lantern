import LanternProofs.ARM64.StorePrune.Transition

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem keepFrame {b : Lantern.Reference.Memory} (ha : Admitted e m a) (h : At e i s)
    (r : Write a p) (w : Stored (bytes s) b p 8 n) (lt : j < 12) :
    u64At b (slot e j) = (savedWord e j).toNat := by
  refine (wordEq (slotFit ha lt) ?_).trans (h.saved j lt)
  intro q hq
  apply w.away
  have hs := stacked ha (p:=slot e j) (n:=8) (by unfold slot;omega) (by unfold slot;omega) _ hq
  exact fun hp => (ha.entry.stackApart _ hs).2.2 (r.valid _ hp)

theorem keepBytes {b c : Lantern.Reference.Memory} (r : Write a p) (w : Stored b c p 8 n) :
    ∀ q, ¬Writable a q → c q = b q :=
  fun q hq => w.away q (fun hp => hq (r.valid q hp))
private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl





theorem dataWrite (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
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


theorem canStore (ha : Admitted e m a) (h : At e i s) (r : Write a p) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.ready.stable.write
    (ha.entry.writePerm _ (r.valid _ (Lantern.ARM64.ForkDataRoot.byteIn r.fit hj))).2)

end Lantern.Proofs.ARM64.StorePrune
