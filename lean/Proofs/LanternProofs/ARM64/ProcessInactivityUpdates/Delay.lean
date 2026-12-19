import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def delayLog (e : Env) (_a : Args) : List Event := [
    ev e 24,
    ev e 25,
    ev e 26,
    ev e 27]


theorem runDelay (ha : admitted e m a) (_he : Entry m a)
    (lt : a.finalized.toNat < current a)
    (h : Ready e 24 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (current a))
    (g2 : get s 2 = addr (0))
    (g11 : get s 11 = addr (flagsField a))
    (g8 : get s 8 = addr (a.finalized.toNat)) :
    ∃ t, Ready e (if a.finalized.toNat+5 < current a then 29 else 28) t ∧
      Segment e s t (delayLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.config+192) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (current a) ∧
      get t 2 = addr (0) ∧
      get t 11 = addr (flagsField a) := by
  let s24 := s
  have h24 : Ready e 24 s24 := h
  have b24 : s24.mem.read8 = s.mem.read8 := rfl
  have cpu24 : e.prog.evalInst (immOp .ADD 1 1 0xc0) s24 = (put s24 1 (addr (a.config+192))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s24 1 w).advancePC) ((BitVec.ofNat_add (a.config) 192).symm)
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := register ha h24 (by decide)
    (op:=immOp .ADD 1 1 0xc0) rfl rfl rfl 1 (by decide) _ cpu24 [] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24]
  have cpu25 : e.prog.evalInst (immOp .ADD 8 8 0x5) s25 = (put s25 8 (addr (a.finalized.toNat+5))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r24 8 (by decide) (by decide),g8];exact congrArg (fun w => (put s25 8 w).advancePC) ((BitVec.ofNat_add (a.finalized.toNat) 5).symm)
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := register ha h25 (by decide)
    (op:=immOp .ADD 8 8 0x5) rfl rfl rfl 8 (by decide) _ cpu25 [] (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  obtain ⟨s27,h27,p26,flags26,m26,r26⟩ := compareStep ha h26 (by decide) 8 4 rfl
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  obtain ⟨s28,h28,p27,m27,r27⟩ := branch ha h27 (by decide) (j:=29) .CC 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.finalized.toNat+5 < current a)
    (by rw [flags26,subZero,x25,r25 4 (by decide) (by decide),r24 4 (by decide) (by decide),g4,addrVal (finalLt lt),addrVal (currentLt a)])
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  exact ⟨_,
    h28,
    (((p24.join p25).join p26).join p27),
    b28,
    (by rw [r27 0, r26 0, r25 0 (by decide) (by decide), r24 0 (by decide) (by decide), g0]),
    (by rw [r27 1, r26 1, r25 1 (by decide) (by decide), x24]),
    (by rw [r27 3, r26 3, r25 3 (by decide) (by decide), r24 3 (by decide) (by decide), g3]),
    (by rw [r27 7, r26 7, r25 7 (by decide) (by decide), r24 7 (by decide) (by decide), g7]),
    (by rw [r27 10, r26 10, r25 10 (by decide) (by decide), r24 10 (by decide) (by decide), g10]),
    (by rw [r27 4, r26 4, r25 4 (by decide) (by decide), r24 4 (by decide) (by decide), g4]),
    (by rw [r27 2, r26 2, r25 2 (by decide) (by decide), r24 2 (by decide) (by decide), g2]),
    (by rw [r27 11, r26 11, r25 11 (by decide) (by decide), r24 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
