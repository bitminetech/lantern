import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def exitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 33 (rd (record a idx+112) 8),
    ev e 34,
    ev e 35]


theorem runExit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (hi : idx < a.validators)
    (h : Ready e 33 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if (a.exitEpoch idx).toNat ≤ current a then 39 else 36) t ∧
      Segment e s t (exitLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s33 := s
  have h33 : Ready e 33 s33 := h
  have b33 : s33.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := readAt ha h33 (by decide) 8 1 112 (by decide) rfl
    (inRead ha h33 (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=112);omega) ((a.exitEpoch idx).toNat) (by rw [b33,orig];exact he.exitEpoch idx hi)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33]
  obtain ⟨s35,h35,p34,flags34,m34,r34⟩ := compareStep ha h34 (by decide) 2 8 rfl
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  obtain ⟨s36,h36,p35,m35,r35⟩ := branch ha h35 (by decide) (j:=39) .CS 16
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.exitEpoch idx).toNat ≤ current a)
    (by rw [flags34];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r33 2 (by decide) (by decide),g2,x33,addrVal (currentLt a),addrVal (a.exitEpoch idx).toNat_lt])
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  exact ⟨_,
    h36,
    ((p33.join p34).join p35),
    b36,
    (by rw [r35 0, r34 0, r33 0 (by decide) (by decide), g0]),
    (by rw [r35 3, r34 3, r33 3 (by decide) (by decide), g3]),
    (by rw [r35 5, r34 5, r33 5 (by decide) (by decide), g5]),
    (by rw [r35 6, r34 6, r33 6 (by decide) (by decide), g6]),
    (by rw [r35 11, r34 11, r33 11 (by decide) (by decide), g11]),
    (by rw [r35 4, r34 4, r33 4 (by decide) (by decide), g4]),
    (by rw [r35 1, r34 1, r33 1 (by decide) (by decide), g1]),
    (by rw [r35 2, r34 2, r33 2 (by decide) (by decide), g2]),
    (by rw [r35 7, r34 7, r33 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
