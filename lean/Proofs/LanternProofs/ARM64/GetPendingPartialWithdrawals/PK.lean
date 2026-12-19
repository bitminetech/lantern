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

def pkLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 45 (rd (cursor a j+32) 8),
    ev e 46,
    ev e 47]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e 45 s)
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
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e (if w.validatorIndex ≠ named idx then 52 else 48) t ∧
      Segment e s t (pkLog e a j) ∧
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
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (cursor a j) ∧
      get t 6 = addr (n+1) := by
  let s45 := s
  have h45 : Ready e 45 s45 := h
  have b45 : s45.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := readAt ha h45 (by decide) 8 3 32 (by decide) rfl
    (inRead ha h45 (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (cursor a j) 32).symm) (w.validatorIndex.toNat) (by rw [b45];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45]
  obtain ⟨s47,h47,p46,flags46,m46,r46⟩ := compareStep ha h46 (by decide) 8 7 rfl
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  obtain ⟨s48,h48,p47,m47,r47⟩ := branch ha h47 (by decide) (j:=52) .NE 20
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (w.validatorIndex ≠ named idx)
    (by rw [flags46,x45,r45 7 (by decide) (by decide),g7];simp only [ConditionHolds,subZ,different];exact tagIndex _ _)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  exact ⟨_,
    h48,
    ((p45.join p46).join p47),
    b48,
    (by rw [r47 0, r46 0, r45 0 (by decide) (by decide), g0]),
    (by rw [r47 2, r46 2, r45 2 (by decide) (by decide), g2]),
    (by rw [r47 4, r46 4, r45 4 (by decide) (by decide), g4]),
    (by rw [r47 11, r46 11, r45 11 (by decide) (by decide), g11]),
    (by rw [r47 9, r46 9, r45 9 (by decide) (by decide), g9]),
    (by rw [r47 10, r46 10, r45 10 (by decide) (by decide), g10]),
    (by rw [r47 12, r46 12, r45 12 (by decide) (by decide), g12]),
    (by rw [r47 13, r46 13, r45 13 (by decide) (by decide), g13]),
    (by rw [r47 5, r46 5, r45 5 (by decide) (by decide), g5]),
    (by rw [r47 7, r46 7, r45 7 (by decide) (by decide), g7]),
    (by rw [r47 1, r46 1, r45 1 (by decide) (by decide), g1]),
    (by rw [r47 3, r46 3, r45 3 (by decide) (by decide), g3]),
    (by rw [r47 6, r46 6, r45 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
