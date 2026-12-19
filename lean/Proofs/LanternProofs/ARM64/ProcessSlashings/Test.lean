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
def testLog (e : Env) (_a : Args) : List Event := [
    ev e 14]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 14 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if a.validators - idx = 0 then 27 else 15) t ∧
      Segment e s t (testLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s14 := s
  have h14 : Ready e 14 s14 := h
  have b14 : s14.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s15,h15,p14,m14,r14⟩ := cbz ha h14 (by decide) (j:=27) 4 (52)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators - idx = 0)
    (by rw [g4];exact addrZero (leftLt he idx))
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14]
  exact ⟨_,
    h15,
    p14,
    b15,
    (by rw [r14 0, g0]),
    (by rw [r14 3, g3]),
    (by rw [r14 10, g10]),
    (by rw [r14 4, g4]),
    (by rw [r14 1, g1]),
    (by rw [r14 2, g2]),
    (by rw [r14 7, g7])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
