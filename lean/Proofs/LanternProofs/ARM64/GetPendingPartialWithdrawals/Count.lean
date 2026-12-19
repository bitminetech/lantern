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

def countLog (e : Env) (a : Args) : List Event := [
    ev e 29 (rd (a.out+32) 8),
    ev e 30,
    ev e 31]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k)) :
    ∃ t, Ready e (if portion a ≤ ws.size then 160 else 32) t ∧
      Segment e s t (countLog e a) ∧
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
      get t 8 = addr (ws.size) := by
  let s29 := s
  have h29 : Ready e 29 s29 := h
  have b29 : s29.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := readAt ha h29 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h29 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b29];exact pub.count.2)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29]
  obtain ⟨s31,h31,p30,flags30,m30,r30⟩ := cmpConstant ha h30 (by decide) 8 (if a.mode.preset = .mainnet then 8 else 2) rfl
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  obtain ⟨s32,h32,p31,m31,r31⟩ := branch ha h31 (by decide) (j:=160) .CS 516
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (portion a ≤ ws.size)
    (by rw [flags30];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x29,addrVal (Nat.lt_of_le_of_lt small (limitLt a))];rw [modePreset];unfold portion;cases a.preset <;> rfl)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  exact ⟨_,
    h32,
    ((p29.join p30).join p31),
    b32,
    (by rw [r31 0, r30 0, r29 0 (by decide) (by decide), g0]),
    (by rw [r31 2, r30 2, r29 2 (by decide) (by decide), g2]),
    (by rw [r31 4, r30 4, r29 4 (by decide) (by decide), g4]),
    (by rw [r31 11, r30 11, r29 11 (by decide) (by decide), g11]),
    (by rw [r31 9, r30 9, r29 9 (by decide) (by decide), g9]),
    (by rw [r31 10, r30 10, r29 10 (by decide) (by decide), g10]),
    (by rw [r31 12, r30 12, r29 12 (by decide) (by decide), g12]),
    (by rw [r31 13, r30 13, r29 13 (by decide) (by decide), g13]),
    (by rw [r31 5, r30 5, r29 5 (by decide) (by decide), g5]),
    (by rw [r31 8, r30 8, x29])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
