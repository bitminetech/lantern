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

def checkexitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 30 (rd (record a idx+88) 8),
    ev e 31,
    ev e 32]


theorem runCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx))
    (orig : s.mem.read8 = m)
    (h : Ready e 30 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e (if ¬far a idx then 80 else 33) t ∧
      Segment e s t (checkexitLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) := by
  let s30 := s
  have h30 : Ready e 30 s30 := h
  have b30 : s30.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 8 5 88 (by decide) rfl
    (inRead ha h30 (withdrawSpan he hi).fit (withdrawSpan he hi).rd)
    (by rw [g5];exact plusAddr _ 88 _ rfl) ((a.builder idx).withdrawableEpoch.toNat) (by rw [b30,orig];exact he.exits idx hi)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30]
  have cpu31 : e.prog.evalInst (immOp .ADD 8 8 0x1) s31 = (put s31 8 (addr ((a.builder idx).withdrawableEpoch.toNat+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x30];exact congrArg (fun w => (put s31 8 w).advancePC) ((plusAddr _ 1 _ rfl))
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  obtain ⟨s33,h33,p32,m32,r32⟩ := cbnz ha h32 (by decide) (j:=80) 8 (192)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (¬far a idx)
    (by rw [x31];exact farSucc a idx)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  exact ⟨_,
    h33,
    ((p30.join p31).join p32),
    b33,
    (by rw [r32 0, r31 0 (by decide) (by decide), r30 0 (by decide) (by decide), g0]),
    (by rw [r32 1, r31 1 (by decide) (by decide), r30 1 (by decide) (by decide), g1]),
    (by rw [r32 2, r31 2 (by decide) (by decide), r30 2 (by decide) (by decide), g2]),
    (by rw [r32 4, r31 4 (by decide) (by decide), r30 4 (by decide) (by decide), g4]),
    (by rw [r32 5, r31 5 (by decide) (by decide), r30 5 (by decide) (by decide), g5]),
    (by rw [r32 6, r31 6 (by decide) (by decide), r30 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
