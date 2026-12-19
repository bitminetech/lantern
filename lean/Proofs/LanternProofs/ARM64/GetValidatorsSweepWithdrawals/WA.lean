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

def waLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 57 (rd (dest a j+80) 8),
    ev e 58,
    ev e 59,
    ev e 60]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e 57 s)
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
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if 2^64 ≤ sum.toNat+w.amount.toNat then 173 else 61) t ∧
      Segment e s t (waLog e a j) ∧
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
      get t 1 = addr (sum.toNat+w.amount.toNat) ∧
      get t 3 = addr (dest a j) ∧
      get t 6 = addr (n+1) := by
  let s57 := s
  have h57 : Ready e 57 s57 := h
  have b57 : s57.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := readAt ha h57 (by decide) 8 3 80 (by decide) rfl
    (readOut ha h57 (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)))
    (by rw [g3];exact (BitVec.ofNat_add (dest a j) 80).symm) (w.amount.toNat) (by rw [b57];exact ahead.2.2)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57]
  have cpu58 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) s58 = (put s58 1 (addr (sum.toNat+w.amount.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 1) (r 8)) s58 = _
    rw [addRegStep,r57 1 (by decide) (by decide),g1,x57]
    exact congrArg (fun w => (put s58 1 w).advancePC) ((BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm)
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := register ha h58 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu58 [] (Event.mk.injEq .. |>.mpr ⟨h58.pc,h58.sp,rfl,rfl⟩)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58];exact b58
  obtain ⟨s60,h60,p59,flags59,m59,r59⟩ := compareStep ha h59 (by decide) 1 8 rfl
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  obtain ⟨s61,h61,p60,m60,r60⟩ := branch ha h60 (by decide) (j:=173) .CC 452
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ sum.toNat+w.amount.toNat)
    (by rw [flags59,subZero,x58,r58 8 (by decide) (by decide),x57];exact carry _ _)
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  exact ⟨_,
    h61,
    (((p57.join p58).join p59).join p60),
    b61,
    (by rw [r60 0, r59 0, r58 0 (by decide) (by decide), r57 0 (by decide) (by decide), g0]),
    (by rw [r60 2, r59 2, r58 2 (by decide) (by decide), r57 2 (by decide) (by decide), g2]),
    (by rw [r60 4, r59 4, r58 4 (by decide) (by decide), r57 4 (by decide) (by decide), g4]),
    (by rw [r60 11, r59 11, r58 11 (by decide) (by decide), r57 11 (by decide) (by decide), g11]),
    (by rw [r60 9, r59 9, r58 9 (by decide) (by decide), r57 9 (by decide) (by decide), g9]),
    (by rw [r60 10, r59 10, r58 10 (by decide) (by decide), r57 10 (by decide) (by decide), g10]),
    (by rw [r60 12, r59 12, r58 12 (by decide) (by decide), r57 12 (by decide) (by decide), g12]),
    (by rw [r60 13, r59 13, r58 13 (by decide) (by decide), r57 13 (by decide) (by decide), g13]),
    (by rw [r60 5, r59 5, r58 5 (by decide) (by decide), r57 5 (by decide) (by decide), g5]),
    (by rw [r60 7, r59 7, r58 7 (by decide) (by decide), r57 7 (by decide) (by decide), g7]),
    (by rw [r60 1, r59 1, x58]),
    (by rw [r60 3, r59 3, r58 3 (by decide) (by decide), r57 3 (by decide) (by decide), g3]),
    (by rw [r60 6, r59 6, r58 6 (by decide) (by decide), r57 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
