import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.ARM64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}
def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 84 (rd (cell a idx) 8),
    ev e 85,
    ev e 86]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a idx) = bal xs idx)
    (hi : idx < a.validators)
    (good : valid a idx)
    (h : Ready e 84 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000))
    (g8 : get s 8 = addr (penalty a idx)) :
    ∃ t, Ready e (if penalty a idx ≤ bal xs idx then 88 else 87) t ∧
      Segment e s t (balanceLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      get t 8 = addr (penalty a idx) ∧
      get t 2 = addr (bal xs idx) := by
  let s84 := s
  have h84 : Ready e 84 s84 := h
  have b84 : s84.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s85,h85,p84,x84,r84,m84⟩ := readAt ha h84 (by decide) 2 5 0 (by decide) rfl
    (inRead ha h84 (cellSpan he hi).fit (cellSpan he hi).rd)
    (by rw [g5];exact BitVec.add_zero _) (bal xs idx) (by rw [b84];exact load)
  have b85 : s85.mem.read8 = s.mem.read8 := by rw [m84]
  obtain ⟨s86,h86,p85,flags85,m85,r85⟩ := compareStep ha h85 (by decide) 2 8 rfl
  have b86 : s86.mem.read8 = s.mem.read8 := by rw [m85];exact b85
  obtain ⟨s87,h87,p86,m86,r86⟩ := branch ha h86 (by decide) (j:=88) .CS 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (penalty a idx ≤ bal xs idx)
    (by rw [flags85];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x84,r84 8 (by decide) (by decide),g8,addrVal (balLt xs idx),addrVal good.2])
  have b87 : s87.mem.read8 = s.mem.read8 := by rw [m86];exact b86
  exact ⟨_,
    h87,
    ((p84.join p85).join p86),
    b87,
    (by rw [r86 3, r85 3, r84 3 (by decide) (by decide), g3]),
    (by rw [r86 1, r85 1, r84 1 (by decide) (by decide), g1]),
    (by rw [r86 4, r85 4, r84 4 (by decide) (by decide), g4]),
    (by rw [r86 0, r85 0, r84 0 (by decide) (by decide), g0]),
    (by rw [r86 5, r85 5, r84 5 (by decide) (by decide), g5]),
    (by rw [r86 6, r85 6, r84 6 (by decide) (by decide), g6]),
    (by rw [r86 7, r85 7, r84 7 (by decide) (by decide), g7]),
    (by rw [r86 11, r85 11, r84 11 (by decide) (by decide), g11]),
    (by rw [r86 8, r85 8, r84 8 (by decide) (by decide), g8]),
    (by rw [r86 2, r85 2, x84])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
