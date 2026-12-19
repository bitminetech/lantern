import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 61 (rd (field a+0) 8),
    ev e 62,
    ev e 63,
    ev e 64,
    ev e 65,
    ev e 66,
    ev e 67 (rd (source a idx+88) 8),
    ev e 68,
    ev e 69]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.builders)
    (h : Ready e 61 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e (if epoch a < due m a idx then 132 else 70) t ∧
      Segment e s t (dueLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (source a idx) := by
  let s61 := s
  have h61 : Ready e 61 s61 := h
  have b61 : s61.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := readAt ha h61 (by decide) 3 9 0 (by decide) rfl
    (inRead ha h61 (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd)
    (by rw [g9];exact BitVec.add_zero _) (a.offset) (by rw [b61];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61]
  have cpu62 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) s62 = (put s62 3 (addr (base a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 0) (r 3)) s62 = _
    rw [addRegStep,r61 0 (by decide) (by decide),g0,x61]
    exact congrArg (fun w => (put s62 3 w).advancePC) ((BitVec.ofNat_add (a.state) (a.offset)).symm)
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  have cpu63 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 5) 59 58) s63 = (put s63 8 (addr (idx*32))).advancePC := by
    change (put s63 8 (get s63 5 <<< (5:Nat))).advancePC = _
    rw [r62 5 (by decide) (by decide),r61 5 (by decide) (by decide),g5,leftShift]
  obtain ⟨s64,h64,p63,x63,r63,m63⟩ := register ha h63 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 5) 59 58) rfl rfl rfl 8 (by decide) _ cpu63 [] (Event.mk.injEq .. |>.mpr ⟨h63.pc,h63.sp,rfl,rfl⟩)
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63];exact b63
  have cpu64 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) s64 = (put s64 3 (addr (base a + idx*32))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 3) (r 8)) s64 = _
    rw [addRegStep,r63 3 (by decide) (by decide),x62,x63]
    exact congrArg (fun w => (put s64 3 w).advancePC) ((BitVec.ofNat_add (base a) (idx*32)).symm)
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := register ha h64 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu64 [] (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64];exact b64
  have cpu65 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 8) .LSL 0) s65 = (put s65 8 (addr (idx*32 + idx*32))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 8)) s65 = _
    rw [addRegStep,r64 8 (by decide) (by decide),x63]
    exact congrArg (fun w => (put s65 8 w).advancePC) ((BitVec.ofNat_add (idx*32) (idx*32)).symm)
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := register ha h65 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu65 [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65];exact b65
  have cpu66 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) s66 = (put s66 3 (addr (source a idx))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 3) (r 8)) s66 = _
    rw [addRegStep,r65 3 (by decide) (by decide),x64,x65]
    exact congrArg (fun w => (put s66 3 w).advancePC) (rowEnd (base a) idx 32)
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66];exact b66
  obtain ⟨s68,h68,p67,x67,r67,m67⟩ := readAt ha h67 (by decide) 8 3 88 (by decide) rfl
    (inRead ha h67 (itemAligned he hi (off:=88) (by decide) (by decide)).fit (itemAligned he hi (off:=88) (by decide) (by decide)).rd)
    (by rw [x66];exact (BitVec.ofNat_add (source a idx) 88).symm) (due m a idx) (by rw [b67];exact (read.read he (itemAligned he hi (off:=88) (by decide) (by decide)).toInput).trans rfl)
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67];exact b67
  obtain ⟨s69,h69,p68,flags68,m68,r68⟩ := compareStep ha h68 (by decide) 13 8 rfl
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68];exact b68
  obtain ⟨s70,h70,p69,m69,r69⟩ := branch ha h69 (by decide) (j:=132) .CC 252
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (epoch a < due m a idx)
    (by rw [flags68,subZero,r67 13 (by decide) (by decide),r66 13 (by decide) (by decide),r65 13 (by decide) (by decide),r64 13 (by decide) (by decide),r63 13 (by decide) (by decide),r62 13 (by decide) (by decide),r61 13 (by decide) (by decide),g13,addrVal (clockLt he),x67,addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69];exact b69
  exact ⟨_,
    h70,
    ((((((((p61.join p62).join p63).join p64).join p65).join p66).join p67).join p68).join p69),
    b70,
    (by rw [r69 0, r68 0, r67 0 (by decide) (by decide), r66 0 (by decide) (by decide), r65 0 (by decide) (by decide), r64 0 (by decide) (by decide), r63 0 (by decide) (by decide), r62 0 (by decide) (by decide), r61 0 (by decide) (by decide), g0]),
    (by rw [r69 2, r68 2, r67 2 (by decide) (by decide), r66 2 (by decide) (by decide), r65 2 (by decide) (by decide), r64 2 (by decide) (by decide), r63 2 (by decide) (by decide), r62 2 (by decide) (by decide), r61 2 (by decide) (by decide), g2]),
    (by rw [r69 4, r68 4, r67 4 (by decide) (by decide), r66 4 (by decide) (by decide), r65 4 (by decide) (by decide), r64 4 (by decide) (by decide), r63 4 (by decide) (by decide), r62 4 (by decide) (by decide), r61 4 (by decide) (by decide), g4]),
    (by rw [r69 11, r68 11, r67 11 (by decide) (by decide), r66 11 (by decide) (by decide), r65 11 (by decide) (by decide), r64 11 (by decide) (by decide), r63 11 (by decide) (by decide), r62 11 (by decide) (by decide), r61 11 (by decide) (by decide), g11]),
    (by rw [r69 9, r68 9, r67 9 (by decide) (by decide), r66 9 (by decide) (by decide), r65 9 (by decide) (by decide), r64 9 (by decide) (by decide), r63 9 (by decide) (by decide), r62 9 (by decide) (by decide), r61 9 (by decide) (by decide), g9]),
    (by rw [r69 10, r68 10, r67 10 (by decide) (by decide), r66 10 (by decide) (by decide), r65 10 (by decide) (by decide), r64 10 (by decide) (by decide), r63 10 (by decide) (by decide), r62 10 (by decide) (by decide), r61 10 (by decide) (by decide), g10]),
    (by rw [r69 12, r68 12, r67 12 (by decide) (by decide), r66 12 (by decide) (by decide), r65 12 (by decide) (by decide), r64 12 (by decide) (by decide), r63 12 (by decide) (by decide), r62 12 (by decide) (by decide), r61 12 (by decide) (by decide), g12]),
    (by rw [r69 13, r68 13, r67 13 (by decide) (by decide), r66 13 (by decide) (by decide), r65 13 (by decide) (by decide), r64 13 (by decide) (by decide), r63 13 (by decide) (by decide), r62 13 (by decide) (by decide), r61 13 (by decide) (by decide), g13]),
    (by rw [r69 5, r68 5, r67 5 (by decide) (by decide), r66 5 (by decide) (by decide), r65 5 (by decide) (by decide), r64 5 (by decide) (by decide), r63 5 (by decide) (by decide), r62 5 (by decide) (by decide), r61 5 (by decide) (by decide), g5]),
    (by rw [r69 7, r68 7, r67 7 (by decide) (by decide), r66 7 (by decide) (by decide), r65 7 (by decide) (by decide), r64 7 (by decide) (by decide), r63 7 (by decide) (by decide), r62 7 (by decide) (by decide), r61 7 (by decide) (by decide), g7]),
    (by rw [r69 1, r68 1, r67 1 (by decide) (by decide), r66 1 (by decide) (by decide), r65 1 (by decide) (by decide), r64 1 (by decide) (by decide), r63 1 (by decide) (by decide), r62 1 (by decide) (by decide), r61 1 (by decide) (by decide), g1]),
    (by rw [r69 3, r68 3, r67 3 (by decide) (by decide), x66])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
