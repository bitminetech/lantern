import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

def testLog (e : Env) (_a : Args) : List Event := [
    ev e 8]


theorem runTest (ha : admitted e m a)
    (hn : n < 2^64)
    (h : Ready e 8 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g7 : get s 7 = addr (field a))
    (g8 : get s 8 = addr (pos a idx))
    (g6 : get s 6 = addr (now m a))
    (g9 : get s 9 = addr (n)) :
    ∃ t, Ready e (if n = 0 then 17 else 9) t ∧
      Segment e s t (testLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 7 = addr (field a) ∧
      get t 8 = addr (pos a idx) ∧
      get t 6 = addr (now m a) ∧
      get t 9 = addr (n) := by
  let s8 := s
  have h8 : Ready e 8 s8 := h
  have b8 : s8.mem.read8 = m := orig
  obtain ⟨s9,h9,p8,m8,r8⟩ := cbz ha h8 (by decide) (j:=17) 9 36
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (n = 0)
    (by rw [g9];exact addrZero hn)
  have b9 : s9.mem.read8 = m := by rw [m8];exact b8
  exact ⟨_,
    h9,
    p8,
    b9,
    (by rw [r8 0, g0]),
    (by rw [r8 1, g1]),
    (by rw [r8 2, g2]),
    (by rw [r8 3, g3]),
    (by rw [r8 4, g4]),
    (by rw [r8 5, g5]),
    (by rw [r8 7, g7]),
    (by rw [r8 8, g8]),
    (by rw [r8 6, g6]),
    (by rw [r8 9, g9])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
