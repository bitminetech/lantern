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

def extendLog (e : Env) (a : Args) : List Event := [
    ev e 25 (rd (field a+8) 8),
    ev e 26,
    ev e 27 (wr (field a+8) 8)]


theorem runExtend (ha : admitted e m a) (he : Entry m a)
    (eq : index m a = a.count) (ok : enough m a)
    (h : Ready e 25 s) (orig : s.mem.read8 = m)
    (_g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g7 : get s 7 = addr (field a))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 28 t ∧
      Segment e s t (extendLog e a) ∧
      Bank m a 0 t.mem.read8 ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s25 := s
  have h25 : Ready e 25 s25 := h
  have b25 : s25.mem.read8 = m := orig
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := readAt ha h25 (by decide) 9 7 8 (by decide) rfl
    (inRead ha h25 (countSpan he).fit (countSpan he).rd)
    (by rw [g7];exact (BitVec.ofNat_add (field a) 8).symm) (a.count) (by rw [b25];exact he.length)
  have b26 : s26.mem.read8 = m := by rw [m25];exact b25
  have cpu26 : e.prog.evalInst (immOp .ADD 9 9 0x1) s26 = (put s26 9 (addr (a.count+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x25];exact congrArg (fun w => (put s26 9 w).advancePC) (BitVec.ofNat_add a.count 1).symm
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := register ha h26 (by decide)
    (op:=immOp .ADD 9 9 0x1) rfl rfl rfl 9 (by decide) _ cpu26 [] (Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,rfl,rfl⟩)
  have b27 : s27.mem.read8 = m := by rw [m26];exact b26
  obtain ⟨s28,h28,p27,wr27,r27⟩ := publish ha h27 (by decide)
    (countSpan he).fit (countWrite he) 9 7 8 rfl
    (by rw [r26 7 (by decide) (by decide),r25 7 (by decide) (by decide),g7];exact (BitVec.ofNat_add (field a) 8).symm) (v:=a.count+1) (incLt he) x26
  rw [b27] at wr27
  have b28 := appendBank he eq ok wr27
  exact ⟨_,
    h28,
    ((p25.join p26).join p27),
    b28,
    (by rw [r27 1, r26 1 (by decide) (by decide), r25 1 (by decide) (by decide), g1]),
    (by rw [r27 2, r26 2 (by decide) (by decide), r25 2 (by decide) (by decide), g2]),
    (by rw [r27 3, r26 3 (by decide) (by decide), r25 3 (by decide) (by decide), g3]),
    (by rw [r27 4, r26 4 (by decide) (by decide), r25 4 (by decide) (by decide), g4]),
    (by rw [r27 5, r26 5 (by decide) (by decide), r25 5 (by decide) (by decide), g5]),
    (by rw [r27 8, r26 8 (by decide) (by decide), r25 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
