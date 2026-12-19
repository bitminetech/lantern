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
def bumpLog (e : Env) (_a : Args) : List Event := [
    ev e 40,
    ev e 41,
    ev e 42]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    (hi : idx < window a.preset)
    (h : Ready e 40 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g4 : get s 4 = addr (window a.preset - idx))
    (g1 : get s 1 = addr (slash a idx))
    (g8 : get s 8 = addr (acc)) :
    ∃ t, Ready e (if idx+1 < window a.preset then 37 else 43) t ∧
      Segment e s t (bumpLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 4 = addr (window a.preset-(idx+1)) ∧
      get t 1 = addr (slash a (idx+1)) ∧
      get t 8 = addr (acc) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : s40.mem.read8 = s.mem.read8 := rfl
  have cpu40 : e.prog.evalInst (immOp .ADD 1 1 0x8) s40 = (put s40 1 (addr (slash a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s40 1 w).advancePC) (plusAddr (slash a idx) (8) (slash a (idx+1)) (by unfold slash;omega))
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := register ha h40 (by decide)
    (op:=immOp .ADD 1 1 0x8) rfl rfl rfl 1 (by decide) _ cpu40 [] (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40]
  have cpu41 : e.prog.evalInst (immOp .SUB 4 4 0x1) s41 = (put s41 4 (addr (window a.preset-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 4 4 1) s41 = (put s41 4 (get s41 4 - 1)).advancePC := by
      change (put s41 4 (AddWithCarry64 (get s41 4) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r40 4 (by decide) (by decide),g4,decLeft hi]
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := register ha h41 (by decide)
    (op:=immOp .SUB 4 4 0x1) rfl rfl rfl 4 (by decide) _ cpu41 [] (Event.mk.injEq .. |>.mpr ⟨h41.pc,h41.sp,rfl,rfl⟩)
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41];exact b41
  obtain ⟨s43,h43,p42,m42,r42⟩ := cbnz ha h42 (by decide) (j:=37) 4 (-20)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (idx+1 < window a.preset)
    (by rw [x41];exact nonzero hi (by have := bounds he;omega))
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42];exact b42
  exact ⟨_,
    h43,
    ((p40.join p41).join p42),
    b43,
    (by rw [r42 0, r41 0 (by decide) (by decide), r40 0 (by decide) (by decide), g0]),
    (by rw [r42 3, r41 3 (by decide) (by decide), r40 3 (by decide) (by decide), g3]),
    (by rw [r42 10, r41 10 (by decide) (by decide), r40 10 (by decide) (by decide), g10]),
    (by rw [r42 7, r41 7 (by decide) (by decide), r40 7 (by decide) (by decide), g7]),
    (by rw [r42 4, x41]),
    (by rw [r42 1, r41 1 (by decide) (by decide), x40]),
    (by rw [r42 8, r41 8 (by decide) (by decide), r40 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
