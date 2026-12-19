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

def waLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 61 (rd (dest a j+80) 8),
    ev e 62,
    ev e 63,
    ev e 64]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e 61 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (dest a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if 2^64 ≤ sum.toNat+w.amount.toNat then 168 else 65) t ∧
      Segment e s t (waLog e a j) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 7 = addr (idx) ∧
      get t 1 = addr (sum.toNat+w.amount.toNat) ∧
      get t 3 = addr (dest a j) ∧
      get t 6 = addr (n+1) := by
  let s61 := s
  have h61 : Ready e 61 s61 := h
  have b61 : s61.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := readAt ha h61 (by decide) 8 3 80 (by decide) rfl
    (readOut ha h61 (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)))
    (by rw [g3];exact (BitVec.ofNat_add (dest a j) 80).symm) (w.amount.toNat) (by rw [b61];exact ahead.2.2)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61]
  have cpu62 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) s62 = (put s62 1 (addr (sum.toNat+w.amount.toNat))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 1) (r 8)) s62 = _
    rw [addRegStep,r61 1 (by decide) (by decide),g1,x61]
    exact congrArg (fun w => (put s62 1 w).advancePC) ((BitVec.ofNat_add (sum.toNat) (w.amount.toNat)).symm)
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 1) (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  obtain ⟨s64,h64,p63,flags63,m63,r63⟩ := compareStep ha h63 (by decide) 1 8 rfl
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63];exact b63
  obtain ⟨s65,h65,p64,m64,r64⟩ := branch ha h64 (by decide) (j:=168) .CC 416
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ sum.toNat+w.amount.toNat)
    (by rw [flags63,subZero,x62,r62 8 (by decide) (by decide),x61];exact carry _ _)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64];exact b64
  exact ⟨_,
    h65,
    (((p61.join p62).join p63).join p64),
    b65,
    (by rw [r64 0, r63 0, r62 0 (by decide) (by decide), r61 0 (by decide) (by decide), g0]),
    (by rw [r64 2, r63 2, r62 2 (by decide) (by decide), r61 2 (by decide) (by decide), g2]),
    (by rw [r64 4, r63 4, r62 4 (by decide) (by decide), r61 4 (by decide) (by decide), g4]),
    (by rw [r64 11, r63 11, r62 11 (by decide) (by decide), r61 11 (by decide) (by decide), g11]),
    (by rw [r64 9, r63 9, r62 9 (by decide) (by decide), r61 9 (by decide) (by decide), g9]),
    (by rw [r64 10, r63 10, r62 10 (by decide) (by decide), r61 10 (by decide) (by decide), g10]),
    (by rw [r64 12, r63 12, r62 12 (by decide) (by decide), r61 12 (by decide) (by decide), g12]),
    (by rw [r64 13, r63 13, r62 13 (by decide) (by decide), r61 13 (by decide) (by decide), g13]),
    (by rw [r64 5, r63 5, r62 5 (by decide) (by decide), r61 5 (by decide) (by decide), g5]),
    (by rw [r64 7, r63 7, r62 7 (by decide) (by decide), r61 7 (by decide) (by decide), g7]),
    (by rw [r64 1, r63 1, x62]),
    (by rw [r64 3, r63 3, r62 3 (by decide) (by decide), r61 3 (by decide) (by decide), g3]),
    (by rw [r64 6, r63 6, r62 6 (by decide) (by decide), r61 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
