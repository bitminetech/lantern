import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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

def fullLog (e : Env) (_a : Args) : List Event := [
    ev e 32,
    ev e 33,
    ev e 34]


theorem runFull (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e 32 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g8 : get s 8 = addr (ws.size)) :
    ∃ t, Ready e (if limit a ≤ ws.size+a.used then 160 else 35) t ∧
      Segment e s t (fullLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) := by
  let s32 := s
  have h32 : Ready e 32 s32 := h
  have b32 : s32.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu32 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 11) .LSL 0) s32 = (put s32 8 (addr (ws.size+a.used))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 11)) s32 = _
    rw [addRegStep,g8,g11]
    exact congrArg (fun w => (put s32 8 w).advancePC) ((BitVec.ofNat_add (ws.size) (a.used)).symm)
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 11) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32]
  obtain ⟨s34,h34,p33,flags33,m33,r33⟩ := cmpConstant ha h33 (by decide) 8 (if a.mode.preset = .mainnet then 15 else 3) rfl
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33];exact b33
  obtain ⟨s35,h35,p34,m34,r34⟩ := branch ha h34 (by decide) (j:=160) .CS 504
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (limit a ≤ ws.size+a.used)
    (by rw [flags33];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x32,addrVal (bothLt small valid)];rw [modePreset];unfold limit maxCount;cases a.preset <;> rfl)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  exact ⟨_,
    h35,
    ((p32.join p33).join p34),
    b35,
    (by rw [r34 0, r33 0, r32 0 (by decide) (by decide), g0]),
    (by rw [r34 2, r33 2, r32 2 (by decide) (by decide), g2]),
    (by rw [r34 4, r33 4, r32 4 (by decide) (by decide), g4]),
    (by rw [r34 11, r33 11, r32 11 (by decide) (by decide), g11]),
    (by rw [r34 9, r33 9, r32 9 (by decide) (by decide), g9]),
    (by rw [r34 10, r33 10, r32 10 (by decide) (by decide), g10]),
    (by rw [r34 12, r33 12, r32 12 (by decide) (by decide), g12]),
    (by rw [r34 13, r33 13, r32 13 (by decide) (by decide), g13]),
    (by rw [r34 5, r33 5, r32 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
