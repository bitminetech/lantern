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
def writeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 88,
    ev e 89 (wr (cell a idx) 8)]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e 88 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000))
    (g2 : get s 2 = addr (bal xs idx))
    (g8 : get s 8 = addr (min (bal xs idx) (penalty a idx))) :
    ∃ t, Ready e 90 t ∧
      Segment e s t (writeLog e a idx) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a idx) 8 (bal xs idx - penalty a idx) ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  let s88 := s
  have h88 : Ready e 88 s88 := h
  have b88 : s88.mem.read8 = s.mem.read8 := rfl
  have cpu88 : e.prog.evalInst (.addSubShift .W64 .SUB (r 2) (r 2) (r 8) .LSL 0) s88 = (put s88 2 (addr (bal xs idx - penalty a idx))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 2) (r 2) (r 8)) s88 = _
    rw [subRegStep,g2,g8,debitDiff]
  obtain ⟨s89,h89,p88,x88,r88,m88⟩ := register ha h88 (by decide)
    (op:=.addSubShift .W64 .SUB (r 2) (r 2) (r 8) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu88 [] (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have b89 : s89.mem.read8 = s.mem.read8 := by rw [m88]
  obtain ⟨s90,h90,p89,wr89,r89⟩ := publish ha h89 (by decide)
    (cellSpan he hi).fit (cellSpan he hi).wr 2 5 0 rfl
    (by rw [r88 5 (by decide) (by decide),g5];exact BitVec.add_zero _) (v:=bal xs idx - penalty a idx) (by have := balLt xs idx;omega) (by rw [ite_eq_right (by decide)];exact x88)
  rw [b89] at wr89
  have b90 := wr89
  exact ⟨_,
    h90,
    (p88.join p89),
    b90,
    (by rw [r89 3, r88 3 (by decide) (by decide), g3]),
    (by rw [r89 1, r88 1 (by decide) (by decide), g1]),
    (by rw [r89 4, r88 4 (by decide) (by decide), g4]),
    (by rw [r89 0, r88 0 (by decide) (by decide), g0]),
    (by rw [r89 5, r88 5 (by decide) (by decide), g5]),
    (by rw [r89 6, r88 6 (by decide) (by decide), g6]),
    (by rw [r89 7, r88 7 (by decide) (by decide), g7]),
    (by rw [r89 11, r88 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
