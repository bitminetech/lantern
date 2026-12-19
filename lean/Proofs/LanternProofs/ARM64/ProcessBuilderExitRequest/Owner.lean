import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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
variable {pos acc : Nat}

def ownerLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    ev e 51 (rd (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) 8),
    ev e 52,
    ev e 53]


theorem runOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc))
    (orig : s.mem.read8 = m)
    (h : Ready e 51 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.state+a.start+40*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.count-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if idx ≠ (item a false pos).builderIndex.toNat then 57 else 54) t ∧
      Segment e s t (ownerLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.state+a.start+40*pos) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.count-pos) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : s51.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := readAt ha h51 (by decide) 8 1 32 (by decide) rfl
    (inRead ha h51 (indexSpan he (pay:=false) hj).fit (indexSpan he (pay:=false) hj).rd)
    (by rw [g1];exact plusAddr _ 32 _ rfl) ((item a false pos).builderIndex.toNat) (by rw [b51,orig];exact (he.queued false pos hj).2)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51]
  obtain ⟨s53,h53,p52,flags52,m52,r52⟩ := compareStep ha h52 (by decide) 6 8 rfl
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52];exact b52
  obtain ⟨s54,h54,p53,m53,r53⟩ := branch ha h53 (by decide) (j:=57) .NE (16)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx ≠ (item a false pos).builderIndex.toNat)
    (by rw [flags52,r51 6 (by decide) (by decide),g6,x51];simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by have := bounds he;omega) (UInt64.toNat_lt _))
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53];exact b53
  exact ⟨_,
    h54,
    ((p51.join p52).join p53),
    b54,
    (by rw [r53 0, r52 0, r51 0 (by decide) (by decide), g0]),
    (by rw [r53 1, r52 1, r51 1 (by decide) (by decide), g1]),
    (by rw [r53 2, r52 2, r51 2 (by decide) (by decide), g2]),
    (by rw [r53 3, r52 3, r51 3 (by decide) (by decide), g3]),
    (by rw [r53 4, r52 4, r51 4 (by decide) (by decide), g4]),
    (by rw [r53 5, r52 5, r51 5 (by decide) (by decide), g5]),
    (by rw [r53 6, r52 6, r51 6 (by decide) (by decide), g6]),
    (by rw [r53 7, r52 7, r51 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
