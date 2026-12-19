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
def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 71 (rd (record a idx+120) 8),
    ev e 72,
    ev e 73]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (record a idx+120) = withdraw a idx)
    (hi : idx < a.validators)
    (h : Ready e 71 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (if withdraw a idx ≠ due a then 90 else 74) t ∧
      Segment e s t (dueLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  let s71 := s
  have h71 : Ready e 71 s71 := h
  have b71 : s71.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := readAt ha h71 (by decide) 8 1 120 (by decide) rfl
    (inRead ha h71 (itemSpan he hi (off:=120) (by decide) (by decide)).fit (itemSpan he hi (off:=120) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=120);omega) (withdraw a idx) (by rw [b71];exact load)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71]
  obtain ⟨s73,h73,p72,flags72,m72,r72⟩ := compareStep ha h72 (by decide) 8 0 rfl
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  obtain ⟨s74,h74,p73,m73,r73⟩ := branch ha h73 (by decide) (j:=90) .NE 68
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (withdraw a idx ≠ due a)
    (by rw [flags72,x71,r71 0 (by decide) (by decide),g0];simp only [ConditionHolds,subZ];exact notEq (GetEligibleValidatorIndices.item (registry a) idx).withdrawableEpoch.toNat_lt (dueLt a))
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  exact ⟨_,
    h74,
    ((p71.join p72).join p73),
    b74,
    (by rw [r73 3, r72 3, r71 3 (by decide) (by decide), g3]),
    (by rw [r73 1, r72 1, r71 1 (by decide) (by decide), g1]),
    (by rw [r73 4, r72 4, r71 4 (by decide) (by decide), g4]),
    (by rw [r73 0, r72 0, r71 0 (by decide) (by decide), g0]),
    (by rw [r73 5, r72 5, r71 5 (by decide) (by decide), g5]),
    (by rw [r73 6, r72 6, r71 6 (by decide) (by decide), g6]),
    (by rw [r73 7, r72 7, r71 7 (by decide) (by decide), g7]),
    (by rw [r73 11, r72 11, r71 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
