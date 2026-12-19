import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 64 (rd (field a+16) 8),
    ev e 65,
    ev e 66,
    ev e 67,
    ev e 68 (rd (account a idx) 8),
    ev e 69,
    ev e 70]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e 64 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e (if balance m a idx < sum.toNat then 173 else 71) t ∧
      Segment e s t (balanceLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 8 = addr (balance m a idx) := by
  let s64 := s
  have h64 : Ready e 64 s64 := h
  have b64 : s64.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := readAt ha h64 (by decide) 3 9 16 (by decide) rfl
    (inRead ha h64 (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).rd)
    (by rw [g9];exact (BitVec.ofNat_add (field a) 16).symm) (a.funds) (by rw [b64];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.funds)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64]
  have cpu65 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) s65 = (put s65 3 (addr (pool a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 0) (r 3)) s65 = _
    rw [addRegStep,r64 0 (by decide) (by decide),g0,x64]
    exact congrArg (fun w => (put s65 3 w).advancePC) ((BitVec.ofNat_add (a.state) (a.funds)).symm)
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := register ha h65 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu65 [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65];exact b65
  have cpu66 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 5) 61 60) s66 = (put s66 8 (addr (idx*8))).advancePC := by
    change (put s66 8 (get s66 5 <<< (3:Nat))).advancePC = _
    rw [r65 5 (by decide) (by decide),r64 5 (by decide) (by decide),g5,leftShift]
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 5) 61 60) rfl rfl rfl 8 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66];exact b66
  have cpu67 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) s67 = (put s67 3 (addr (account a idx))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 3) (r 8)) s67 = _
    rw [addRegStep,r66 3 (by decide) (by decide),x65,x66]
    exact congrArg (fun w => (put s67 3 w).advancePC) ((BitVec.ofNat_add (pool a) (idx*8)).symm)
  obtain ⟨s68,h68,p67,x67,r67,m67⟩ := register ha h67 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu67 [] (Event.mk.injEq .. |>.mpr ⟨h67.pc,h67.sp,rfl,rfl⟩)
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67];exact b67
  obtain ⟨s69,h69,p68,x68,r68,m68⟩ := readAt ha h68 (by decide) 8 3 0 (by decide) rfl
    (inRead ha h68 (accountSpan he hi).fit (accountSpan he hi).rd)
    (by rw [x67];exact BitVec.add_zero _) (balance m a idx) (by rw [b68];exact (read.read he (accountSpan he hi).toInput).trans rfl)
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68];exact b68
  obtain ⟨s70,h70,p69,flags69,m69,r69⟩ := compareStep ha h69 (by decide) 8 1 rfl
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69];exact b69
  obtain ⟨s71,h71,p70,m70,r70⟩ := branch ha h70 (by decide) (j:=173) .CC 412
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (balance m a idx < sum.toNat)
    (by rw [flags69,subZero,x68,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r68 1 (by decide) (by decide),r67 1 (by decide) (by decide),r66 1 (by decide) (by decide),r65 1 (by decide) (by decide),r64 1 (by decide) (by decide),g1,addrVal (UInt64.toNat_lt _)])
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70];exact b70
  exact ⟨_,
    h71,
    ((((((p64.join p65).join p66).join p67).join p68).join p69).join p70),
    b71,
    (by rw [r70 0, r69 0, r68 0 (by decide) (by decide), r67 0 (by decide) (by decide), r66 0 (by decide) (by decide), r65 0 (by decide) (by decide), r64 0 (by decide) (by decide), g0]),
    (by rw [r70 2, r69 2, r68 2 (by decide) (by decide), r67 2 (by decide) (by decide), r66 2 (by decide) (by decide), r65 2 (by decide) (by decide), r64 2 (by decide) (by decide), g2]),
    (by rw [r70 4, r69 4, r68 4 (by decide) (by decide), r67 4 (by decide) (by decide), r66 4 (by decide) (by decide), r65 4 (by decide) (by decide), r64 4 (by decide) (by decide), g4]),
    (by rw [r70 11, r69 11, r68 11 (by decide) (by decide), r67 11 (by decide) (by decide), r66 11 (by decide) (by decide), r65 11 (by decide) (by decide), r64 11 (by decide) (by decide), g11]),
    (by rw [r70 9, r69 9, r68 9 (by decide) (by decide), r67 9 (by decide) (by decide), r66 9 (by decide) (by decide), r65 9 (by decide) (by decide), r64 9 (by decide) (by decide), g9]),
    (by rw [r70 10, r69 10, r68 10 (by decide) (by decide), r67 10 (by decide) (by decide), r66 10 (by decide) (by decide), r65 10 (by decide) (by decide), r64 10 (by decide) (by decide), g10]),
    (by rw [r70 12, r69 12, r68 12 (by decide) (by decide), r67 12 (by decide) (by decide), r66 12 (by decide) (by decide), r65 12 (by decide) (by decide), r64 12 (by decide) (by decide), g12]),
    (by rw [r70 13, r69 13, r68 13 (by decide) (by decide), r67 13 (by decide) (by decide), r66 13 (by decide) (by decide), r65 13 (by decide) (by decide), r64 13 (by decide) (by decide), g13]),
    (by rw [r70 5, r69 5, r68 5 (by decide) (by decide), r67 5 (by decide) (by decide), r66 5 (by decide) (by decide), r65 5 (by decide) (by decide), r64 5 (by decide) (by decide), g5]),
    (by rw [r70 7, r69 7, r68 7 (by decide) (by decide), r67 7 (by decide) (by decide), r66 7 (by decide) (by decide), r65 7 (by decide) (by decide), r64 7 (by decide) (by decide), g7]),
    (by rw [r70 1, r69 1, r68 1 (by decide) (by decide), r67 1 (by decide) (by decide), r66 1 (by decide) (by decide), r65 1 (by decide) (by decide), r64 1 (by decide) (by decide), g1]),
    (by rw [r70 8, r69 8, x68])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
