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
def scanLog (e : Env) (_a : Args) : List Event := [
    ev e 67]


theorem runScan (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 67 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (if a.validators - idx = 0 then 94 else 68) t ∧
      Segment e s t (scanLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  let s67 := s
  have h67 : Ready e 67 s67 := h
  have b67 : s67.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s68,h68,p67,m67,r67⟩ := cbz ha h67 (by decide) (j:=94) 4 (108)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators - idx = 0)
    (by rw [g4];exact addrZero (leftLt he idx))
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67]
  exact ⟨_,
    h68,
    p67,
    b68,
    (by rw [r67 3, g3]),
    (by rw [r67 1, g1]),
    (by rw [r67 4, g4]),
    (by rw [r67 0, g0]),
    (by rw [r67 5, g5]),
    (by rw [r67 6, g6]),
    (by rw [r67 7, g7]),
    (by rw [r67 11, g11])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
