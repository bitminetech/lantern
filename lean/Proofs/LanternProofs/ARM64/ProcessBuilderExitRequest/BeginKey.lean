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

def beginkeyLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    ev e 8]


theorem runBeginKey (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginKey idx))
    (_orig : s.mem.read8 = m)
    (h : Ready e 8 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.size - idx))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e 9 t ∧
      Segment e s t (beginkeyLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.size - idx) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (0) := by
  let s8 := s
  have h8 : Ready e 8 s8 := h
  have b8 : s8.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  have cpu8 : e.prog.evalInst (movZ 7 0x0) s8 = (put s8 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu8 [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8]
  exact ⟨_,
    h9,
    p8,
    b9,
    (by rw [r8 0 (by decide) (by decide), g0]),
    (by rw [r8 1 (by decide) (by decide), g1]),
    (by rw [r8 2 (by decide) (by decide), g2]),
    (by rw [r8 3 (by decide) (by decide), g3]),
    (by rw [r8 4 (by decide) (by decide), g4]),
    (by rw [r8 5 (by decide) (by decide), g5]),
    (by rw [r8 6 (by decide) (by decide), g6]),
    x8⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
