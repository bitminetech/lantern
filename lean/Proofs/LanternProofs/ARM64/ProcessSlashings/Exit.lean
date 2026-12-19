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
def exitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 18 (rd (record a idx+112) 8),
    ev e 19,
    ev e 20]


theorem runExit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (hi : idx < a.validators)
    (h : Ready e 18 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if (a.exitEpoch idx).toNat ≤ current a then 24 else 21) t ∧
      Segment e s t (exitLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s18 := s
  have h18 : Ready e 18 s18 := h
  have b18 : s18.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readAt ha h18 (by decide) 8 1 112 (by decide) rfl
    (inRead ha h18 (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=112);omega) ((a.exitEpoch idx).toNat) (by rw [b18,orig];exact exitEpochRead he idx hi)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18]
  obtain ⟨s20,h20,p19,flags19,m19,r19⟩ := compareStep ha h19 (by decide) 2 8 rfl
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,m20,r20⟩ := branch ha h20 (by decide) (j:=24) .CS 16
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.exitEpoch idx).toNat ≤ current a)
    (by rw [flags19];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r18 2 (by decide) (by decide),g2,x18,addrVal (epochLt a),addrVal (a.exitEpoch idx).toNat_lt])
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  exact ⟨_,
    h21,
    ((p18.join p19).join p20),
    b21,
    (by rw [r20 0, r19 0, r18 0 (by decide) (by decide), g0]),
    (by rw [r20 3, r19 3, r18 3 (by decide) (by decide), g3]),
    (by rw [r20 10, r19 10, r18 10 (by decide) (by decide), g10]),
    (by rw [r20 4, r19 4, r18 4 (by decide) (by decide), g4]),
    (by rw [r20 1, r19 1, r18 1 (by decide) (by decide), g1]),
    (by rw [r20 2, r19 2, r18 2 (by decide) (by decide), g2]),
    (by rw [r20 7, r19 7, r18 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
