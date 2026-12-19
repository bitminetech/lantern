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

def payownerLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    ev e 64 (rd (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) 8),
    ev e 65,
    ev e 66]


theorem runPayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc))
    (orig : s.mem.read8 = m)
    (h : Ready e 64 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (payBase a+56*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (length a-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if idx ≠ (item a true pos).builderIndex.toNat then 70 else 67) t ∧
      Segment e s t (payownerLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (payBase a+56*pos) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (length a-pos) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc) := by
  let s64 := s
  have h64 : Ready e 64 s64 := h
  have b64 : s64.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := readAt ha h64 (by decide) 8 1 40 (by decide) rfl
    (inRead ha h64 (indexSpan he (pay:=true) hj).fit (indexSpan he (pay:=true) hj).rd)
    (by rw [g1];exact plusAddr _ 40 _ (by rfl)) ((item a true pos).builderIndex.toNat) (by rw [b64,orig];exact (he.queued true pos hj).2)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64]
  obtain ⟨s66,h66,p65,flags65,m65,r65⟩ := compareStep ha h65 (by decide) 6 8 rfl
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65];exact b65
  obtain ⟨s67,h67,p66,m66,r66⟩ := branch ha h66 (by decide) (j:=70) .NE (16)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx ≠ (item a true pos).builderIndex.toNat)
    (by rw [flags65,r64 6 (by decide) (by decide),g6,x64];simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by have := bounds he;omega) (UInt64.toNat_lt _))
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66];exact b66
  exact ⟨_,
    h67,
    ((p64.join p65).join p66),
    b67,
    (by rw [r66 0, r65 0, r64 0 (by decide) (by decide), g0]),
    (by rw [r66 1, r65 1, r64 1 (by decide) (by decide), g1]),
    (by rw [r66 2, r65 2, r64 2 (by decide) (by decide), g2]),
    (by rw [r66 3, r65 3, r64 3 (by decide) (by decide), g3]),
    (by rw [r66 4, r65 4, r64 4 (by decide) (by decide), g4]),
    (by rw [r66 5, r65 5, r64 5 (by decide) (by decide), g5]),
    (by rw [r66 6, r65 6, r64 6 (by decide) (by decide), g6]),
    (by rw [r66 7, r65 7, r64 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
