import LanternProofs.ARM64.StorePrune.Publish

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


theorem op59 (ha : Admitted e m a) (h : At e 59 s) :
    ∃ t, At e 40 t ∧ Segment e s t [ev e 59] ∧
      (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let t := s.setPC (atPC e 40)
  have ready : Ready e 40 t := ⟨rfl,h.ready.running,h.ready.stable⟩
  have code : inst e 59 = .b (-76) := by unfold inst;cases e.pr <;> rfl
  have act : e.env.prog.evalInst (.b (-76)) s = t := by
    change s.setPC (s.pc + (-76)) = _
    unfold t;rw [h.ready.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨t,h.change ready rfl rfl rfl,
    one ha h.ready (by decide) code rfl rfl act (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩),fun _ => rfl,rfl⟩

theorem op89 (ha : Admitted e m a) (h : At e 89 s) :
    ∃ t, At e 61 t ∧ Segment e s t [ev e 89] ∧
      (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let t := s.setPC (atPC e 61)
  have ready : Ready e 61 t := ⟨rfl,h.ready.running,h.ready.stable⟩
  have code : inst e 89 = .b (-112) := by unfold inst;cases e.pr <;> rfl
  have act : e.env.prog.evalInst (.b (-112)) s = t := by
    change s.setPC (s.pc + (-112)) = _
    unfold t;rw [h.ready.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨t,h.change ready rfl rfl rfl,
    one ha h.ready (by decide) code rfl rfl act (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩),fun _ => rfl,rfl⟩

theorem op101 (ha : Admitted e m a) (h : At e 101 s) :
    ∃ t, At e 93 t ∧ Segment e s t [ev e 101] ∧
      (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let t := s.setPC (atPC e 93)
  have ready : Ready e 93 t := ⟨rfl,h.ready.running,h.ready.stable⟩
  have code : inst e 101 = .b (-32) := by unfold inst;cases e.pr <;> rfl
  have act : e.env.prog.evalInst (.b (-32)) s = t := by
    change s.setPC (s.pc + (-32)) = _
    unfold t;rw [h.ready.pc];unfold atPC;rw [BitVec.add_assoc];rfl
  exact ⟨t,h.change ready rfl rfl rfl,
    one ha h.ready (by decide) code rfl rfl act (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩),fun _ => rfl,rfl⟩

abbrev loadIdx (d x : Nat) : Instr :=
  .ldr .W64 .X64 false (r d) (.RegOffset (r 20) (r x) .UXTX 3)
abbrev storeIdx (d x : Nat) : Instr := .str .X64 (r d) (.RegOffset (r 20) (r x) .UXTX 3)
private theorem loadIdxStep (p : Program) (s : State) (d x : Nat)
    (hr : s.mem.canRead (get s 20 + (get s x <<< (3 : Nat))) 8 = true) :
    p.evalInst (loadIdx d x) s =
    (put s d (s.mem.read64 (get s 20 + (get s x <<< (3 : Nat))))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 20#5) + (s.readReg64 (.gpr (BitVec.ofNat 5 x)) <<< (3 : Nat))) 8 = true at hr
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,extendVal,hr];rfl

theorem storeIdxStep (p : Program) (s : State) (d x : Nat)
    (hr : s.mem.canWrite (get s 20 + (get s x <<< (3 : Nat))) 8 = true) :
    p.evalInst (storeIdx d x) s =
    (s.setMem (s.mem.write64 (get s 20 + (get s x <<< (3 : Nat))) (get s d))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 20#5) + (s.readReg64 (.gpr (BitVec.ofNat 5 x)) <<< (3 : Nat))) 8 = true at hr
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,extendVal,hr];rfl

theorem readIdx (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    (d x : Nat) (small : d < 31) (code : inst e i = loadIdx d x)
    (sp : s.sp = addr (frame e)) (perm : s.mem.canRead (addr p) 8 = true) (loc : get s 20 + (get s x <<< (3 : Nat)) = addr p) (v : Nat) (val : u64At s.mem.read8 p = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi code rfl rfl d small _ ?_ _ ?_
  · rw [loadIdxStep _ _ _ _ (loc.symm ▸ perm),loc,data]
  · have ad : evalAddrMode s (.RegOffset (r 20) (r x) .UXTX 3) = (addr p,none) := by
      simp [evalAddrMode,extendVal];exact loc
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,by simp [event,dataAccesses,loadIdx,rd,ad,MemWidth.bytes],rfl⟩



theorem op97 (ha : Admitted e m a) (h : At e 97 s) (r : Read a p)
    (loc : get s 20 + (get s 11 <<< (3 : Nat)) = addr p) :
    ∃ t, At e 98 t ∧ Segment e s t [ev e 97 (rd p 8)] ∧
      get t 11 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 11 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readIdx ha h.ready (by decide) 11 11
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
