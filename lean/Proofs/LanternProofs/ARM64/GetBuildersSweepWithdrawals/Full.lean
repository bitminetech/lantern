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

def fullLog (e : Env) (a : Args) : List Event := [
    ev e 27 (rd (a.out+32) 8),
    ev e 28,
    ev e 29,
    ev e 30]


theorem runFull (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e 27 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if limit a ≤ ws.size+a.used then 140 else 31) t ∧
      Segment e s t (fullLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s27 := s
  have h27 : Ready e 27 s27 := h
  have b27 : s27.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := readAt ha h27 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h27 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b27];exact pub.count.2)
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27]
  have cpu28 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 11) .LSL 0) s28 = (put s28 8 (addr (ws.size+a.used))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 11)) s28 = _
    rw [addRegStep,x27,r27 11 (by decide) (by decide),g11]
    exact congrArg (fun w => (put s28 8 w).advancePC) ((BitVec.ofNat_add (ws.size) (a.used)).symm)
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := register ha h28 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 11) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu28 [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  obtain ⟨s30,h30,p29,flags29,m29,r29⟩ := cmpConstant ha h29 (by decide) 8 (if a.preset = .mainnet then 0xf else 3) rfl
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29];exact b29
  obtain ⟨s31,h31,p30,m30,r30⟩ := branch ha h30 (by decide) (j:=140) .CS 440
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (limit a ≤ ws.size+a.used)
    (by rw [flags29];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x28,addrVal (bothLt small valid)];unfold limit maxCount;cases a.preset <;> rfl)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  exact ⟨_,
    h31,
    (((p27.join p28).join p29).join p30),
    b31,
    (by rw [r30 0, r29 0, r28 0 (by decide) (by decide), r27 0 (by decide) (by decide), g0]),
    (by rw [r30 2, r29 2, r28 2 (by decide) (by decide), r27 2 (by decide) (by decide), g2]),
    (by rw [r30 4, r29 4, r28 4 (by decide) (by decide), r27 4 (by decide) (by decide), g4]),
    (by rw [r30 11, r29 11, r28 11 (by decide) (by decide), r27 11 (by decide) (by decide), g11]),
    (by rw [r30 9, r29 9, r28 9 (by decide) (by decide), r27 9 (by decide) (by decide), g9]),
    (by rw [r30 10, r29 10, r28 10 (by decide) (by decide), r27 10 (by decide) (by decide), g10]),
    (by rw [r30 12, r29 12, r28 12 (by decide) (by decide), r27 12 (by decide) (by decide), g12]),
    (by rw [r30 13, r29 13, r28 13 (by decide) (by decide), r27 13 (by decide) (by decide), g13]),
    (by rw [r30 5, r29 5, r28 5 (by decide) (by decide), r27 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
