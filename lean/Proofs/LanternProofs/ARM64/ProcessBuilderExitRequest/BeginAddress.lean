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

def beginaddressLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 33]


theorem runBeginAddress (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginAddress idx))
    (_orig : s.mem.read8 = m)
    (h : Ready e 33 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e 34 t ∧
      Segment e s t (beginaddressLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (0) := by
  let s33 := s
  have h33 : Ready e 33 s33 := h
  have b33 : s33.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  have cpu33 : e.prog.evalInst (movZ 7 0x0) s33 = (put s33 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu33 [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33]
  exact ⟨_,
    h34,
    p33,
    b34,
    (by rw [r33 0 (by decide) (by decide), g0]),
    (by rw [r33 1 (by decide) (by decide), g1]),
    (by rw [r33 2 (by decide) (by decide), g2]),
    (by rw [r33 4 (by decide) (by decide), g4]),
    (by rw [r33 5 (by decide) (by decide), g5]),
    (by rw [r33 6 (by decide) (by decide), g6]),
    x33⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
