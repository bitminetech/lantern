import LanternProofs.ValidatorSweepMatching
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

def fullLog (e : Env) (a : Args) : List Event := [
    ev e 30 (rd (a.out+32) 8),
    ev e 31,
    ev e 32,
    ev e 33]


theorem runFull (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e 30 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if limit a ≤ ws.size+a.used then 165 else 34) t ∧
      Segment e s t (fullLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s30 := s
  have h30 : Ready e 30 s30 := h
  have b30 : s30.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h30 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b30];exact pub.count.2)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30]
  have cpu31 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 11) .LSL 0) s31 = (put s31 8 (addr (ws.size+a.used))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 11)) s31 = _
    rw [addRegStep,x30,r30 11 (by decide) (by decide),g11]
    exact congrArg (fun w => (put s31 8 w).advancePC) ((BitVec.ofNat_add (ws.size) (a.used)).symm)
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 11) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  obtain ⟨s33,h33,p32,flags32,m32,r32⟩ := cmpConstant ha h32 (by decide) 8 (if a.mode.preset = .mainnet then 16 else 4) rfl
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  obtain ⟨s34,h34,p33,m33,r33⟩ := branch ha h33 (by decide) (j:=165) .CS 528
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (limit a ≤ ws.size+a.used)
    (by rw [flags32];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x31,addrVal (bothLt small valid)];rw [modePreset];unfold limit maxCount;cases a.preset <;> rfl)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33];exact b33
  exact ⟨_,
    h34,
    (((p30.join p31).join p32).join p33),
    b34,
    (by rw [r33 0, r32 0, r31 0 (by decide) (by decide), r30 0 (by decide) (by decide), g0]),
    (by rw [r33 2, r32 2, r31 2 (by decide) (by decide), r30 2 (by decide) (by decide), g2]),
    (by rw [r33 4, r32 4, r31 4 (by decide) (by decide), r30 4 (by decide) (by decide), g4]),
    (by rw [r33 11, r32 11, r31 11 (by decide) (by decide), r30 11 (by decide) (by decide), g11]),
    (by rw [r33 9, r32 9, r31 9 (by decide) (by decide), r30 9 (by decide) (by decide), g9]),
    (by rw [r33 10, r32 10, r31 10 (by decide) (by decide), r30 10 (by decide) (by decide), g10]),
    (by rw [r33 12, r32 12, r31 12 (by decide) (by decide), r30 12 (by decide) (by decide), g12]),
    (by rw [r33 13, r32 13, r31 13 (by decide) (by decide), r30 13 (by decide) (by decide), g13]),
    (by rw [r33 5, r32 5, r31 5 (by decide) (by decide), r30 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
