import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Frame

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals hiding field
open Lantern.Proofs.GetValidatorsSweepWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64




theorem shiftSlot (s : State) (prog : Program) (pr : Preset) (d : Nat) :
    prog.evalInst (.bitfield .W64 .UBFM (r d) (r d) (GetIndexForNewBuilder.log2SlotsPerEpoch pr) 63) s =
      (put s d (get s d >>> GetIndexForNewBuilder.log2SlotsPerEpoch pr)).advancePC := by
  cases pr <;> rfl

abbrev loadOne (dst base off : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) (addr off))
abbrev storeOne (src base off : Nat) : Instr :=
  .str .B8 (r src) (.Offset (r base) (addr off))

private theorem loadStep1 (p : Program) (s : State) (dst base off : Nat)
    (hc : s.mem.canRead (get s base + addr off) 1 = true) :
    p.evalInst (loadOne dst base off) s =
      (put s dst ((s.mem.read8 (get s base + addr off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + addr off) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

theorem readOne (ha : admitted e m a) (h : Ready e i s) (hi : i < 175)
    (d base off : Nat) (small : d < 18) (code : inst a i = loadOne d base off)
    (fit : Fits p 1) (read : ∀ q, Within p 1 q → Readable a q)
    (loc : get s base + addr off = addr p) (v : Nat) (val : readLE s.mem.read8 p 1 = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 1)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem := by
  have perm := h.stable.read (ha.2.readPerm _ (read _ (first fit)))
  refine register ha h hi code rfl rfl d small _ ?_ _ ?_
  · rw [loadStep1 _ _ _ _ _ (loc.symm ▸ perm),loc,byte64 s.mem.read8,val]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc,rfl⟩

private theorem storeStep1 (p : Program) (s : State) (src base off : Nat)
    (hc : s.mem.canWrite (get s base + addr off) 1 = true) :
    p.evalInst (storeOne src base off) s =
      (s.setMem (s.mem.write8 (get s base + addr off) ((get s src).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + addr off) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc]
  rfl

theorem publishByte (ha : admitted e m a) (h : Ready e i s) (hi : i < 175)
    (fit : Fits p 1) (out : ∀ q, Within p 1 q → Writable a q)
    (src dest off : Nat) (op : inst a i = storeOne src dest off)
    (eq : get s dest + addr off = addr p) {v : Nat} (valid : v < 256)
    (val : get s src = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 1)] ∧
      Wrote s.mem.read8 t.mem.read8 p 1 v ∧ ∀ j, get t j = get s j := by
  let b := s.mem.write8 (addr p) ((addr v).setWidth 8)
  have sep := ha.2.dataApart _ (out _ (first fit))
  have stable : Stable e b :=
    ⟨fun q im => (read8_write8_ne _ _ (fun heq => sep (by rw [← heq];exact im))).trans (h.stable.unchanged q im),
     fun q => (perm_write8 _ _ q _).trans (h.stable.perm q),
     fun q hz => isLazyFree_write8_false _ _ _ _ (h.stable.lazy q hz)⟩
  have perm := h.stable.write (ha.2.writePerm _ (out _ (first fit))).2
  have cpu := storeStep1 e.prog s src dest off (eq.symm ▸ perm)
  rw [eq,val] at cpu
  have obs : mkEvent (storeOne src dest off) s = ev e i (wr p 1) :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 1]) eq,rfl⟩
  exact ⟨(s.setMem b).advancePC,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.saved,stable⟩,
    one ha h hi op rfl rfl cpu _ obs,⟨written valid (read8_write8_eq ..),
      fun _ nw => read8_write8_ne _ _ (diff fit nw)⟩,fun _ => rfl⟩


end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
