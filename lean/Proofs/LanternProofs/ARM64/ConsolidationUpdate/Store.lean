import LanternProofs.ARM64.ConsolidationUpdate.Queue

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

def Frame (e : Env) (a : Args) (m b : Reference.Memory) :=
  ∀ q, ¬writable .consolidation a q → ¬stack e q → b q = m q
private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl




variable {b c : Reference.Memory}

theorem savedKeep (ha : admitted e m a) (h : savedRegs e b)
    (eq : ∀ q, stack e q → c q = b q) : savedRegs e c := by
  have keep (j : Nat) (hj : j+8 ≤ 64) : u64At c (low e+j) = u64At b (low e+j) :=
    wordEq (localFit ha hj) fun q hq => eq q (localByte ha hj hq)
  exact ⟨(keep 0 (by decide)).trans h.1,(keep 8 (by decide)).trans h.2⟩

theorem outWrite (ha : admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → writable .consolidation a q) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
    (ha.2.writePerm _ (out _ (ForkDataRoot.byteIn fit hj))).2)

theorem publish (ha : admitted e m a) (h : Ready e i s) (hi : i < 49)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → writable .consolidation a q)
    (src dest : Nat) (op : inst e a i = store src dest 0)
    (loc : get s dest = addr p) {v : Nat} (valid : v < 2^64)
    (val : (if src = 31 then 0 else get s src) = addr v)
    (saved : savedRegs e s.mem.read8) (frame : Frame e a m s.mem.read8) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 8)] ∧
      HoldsU64 t.mem.read8 p v ∧ savedRegs e t.mem.read8 ∧ Frame e a m t.mem.read8 ∧
      (∀ q, ¬Within p 8 q → t.mem.read8 q = s.mem.read8 q) ∧ ∀ j, get t j = get s j := by
  let b := s.mem.write64 (addr p) (addr v)
  have stable : Stable e b := stableWrite h.stable fit (fun q hq => ha.2.dataApart q (out q hq)) _
  have eq : get s dest + 0#64 = addr p := (BitVec.add_zero _).trans loc
  have cpu := storeStep e.prog s src dest 0#64 (eq.symm ▸ outWrite ha h fit out)
  rw [eq,val] at cpu
  have obs : mkEvent (store src dest 0) s = ev e i (wr p 8) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) eq,rfl⟩
  have same := read8_write64_outside s.mem p fit (addr v)
  exact ⟨(s.setMem b).advancePC,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.saved,stable⟩,
    one ha h hi op rfl rfl cpu _ obs,⟨valid,(readLE_write64 s.mem _ (addr v) fit).trans (Nat.mod_eq_of_lt valid)⟩,
    savedKeep ha saved (fun q hs => same q (fun z => (ha.2.stackApart q hs).2.2 (out q z))),
    fun q nw ns => (same q (fun z => nw (out q z))).trans (frame q nw ns),same,fun _ => rfl⟩

theorem pairWrite (ha : admitted e m a) (he : Entry .consolidation m a) (h : Data e m a s 40)
    {left epoch : Nat} (l6 : get s 6 = addr left) (e3 : get s 3 = addr epoch)
    (lf : left < 2^64) (ef : epoch < 2^64) :
    ∃ t, Ready e 41 t ∧ Segment e s t [ev e 40 (pair (queue .consolidation a) true)] ∧
      HoldsU64 t.mem.read8 (queue .consolidation a) left ∧ HoldsU64 t.mem.read8 (queue .consolidation a+8) epoch ∧
      savedRegs e t.mem.read8 ∧ Frame e a m t.mem.read8 ∧ ∀ j, get t j = get s j := by
  let q := queue .consolidation a
  have ft : Fits q 16 := queueFit he
  have f1 : Fits q 8 := by unfold Fits at *;omega
  have f2 : Fits (q+8) 8 := ft
  have w1 (p : Reference.Address) (hp : Within q 8 p) : writable .consolidation a p :=
    .inl (show Within q 16 p by unfold Within at *;omega)
  have w2 (p : Reference.Address) (hp : Within (q+8) 8 p) : writable .consolidation a p :=
    .inl (show Within q 16 p by unfold Within at *;omega)
  have c1 := outWrite ha h.ready f1 w1
  have c2 := outWrite ha h.ready f2 w2
  let op := Instr.stp .W64 (r 6) (r 3) (.Offset (r 9) 0)
  let b := pairStore s.mem q (addr left) (addr epoch)
  have ad : evalAddrMode s (.Offset (r 9) 0) = (addr q,none) := by
    change (get s 9 + 0#64,none) = _
    rw [BitVec.add_zero,h.queue]
  have loc : addr q + 8#64 = addr (q+8) := (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst op s = (s.setMem b).advancePC := by
    have cs : checkAddrSPAligned s (.Offset (r 9) 0) = true := rfl
    simp only [op,Program.evalInst,execInstWithSvc,execStp,cs,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,ad,MemWidth.bytes,loc,c1,c2,Bool.and_self,Memory.writeSized,State.readReg]
    change (s.setMem (pairStore s.mem q (get s 6) (get s 3))).advancePC = _
    rw [l6,e3]
  have obs : mkEvent op s = ev e 40 (pair q true) := by
    change Event.mk s.pc s.sp [⟨true,get s 9+0#64,8⟩,⟨true,get s 9+0#64+8#64,8⟩] none = _
    rw [BitVec.add_zero,show get s 9 = addr q from h.queue,loc,h.ready.sp,h.ready.pc];rfl
  have stable : Stable e b := stableWrite (stableWrite h.ready.stable f1
    (fun p hp => ha.2.dataApart p (w1 p hp)) _) f2 (fun p hp => ha.2.dataApart p (w2 p hp)) _
  obtain ⟨l,r,same⟩ := pairResult s.mem (addr left) (addr epoch) ft
  exact ⟨(s.setMem b).advancePC,
    ⟨forward (s:=s.setMem b) h.ready.pc,h.ready.running,h.ready.sp,h.ready.saved,stable⟩,
    one ha h.ready (by decide) (op:=op) rfl rfl rfl cpu _ obs,
    ⟨lf,l.trans (Nat.mod_eq_of_lt lf)⟩,⟨ef,r.trans (Nat.mod_eq_of_lt ef)⟩,
    savedKeep ha h.saved (fun p hs => same p (fun z => (ha.2.stackApart p hs).2.2 (.inl z))),
    fun p nw ns => (same p (fun z => nw (.inl z))).trans (h.outside p ns),fun _ => rfl⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
