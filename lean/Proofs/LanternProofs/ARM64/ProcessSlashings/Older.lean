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
def olderLog (e : Env) (_a : Args) : List Event := [
    ev e 80,
    ev e 81,
    ev e 82]


theorem runOlder (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (fit : product a idx < 2^64) (legacy : modern a.fork ≠ true)
    (h : Ready e 80 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000))
    (g8 : get s 8 = addr (product a idx)) :
    ∃ t, Ready e (if 2^64 ≤ penalty a idx then 97 else 83) t ∧
      Segment e s t (olderLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      get t 8 = addr (product a idx / stake a) := by
  let s80 := s
  have h80 : Ready e 80 s80 := h
  have b80 : s80.mem.read8 = s.mem.read8 := rfl
  have cpu80 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 8) (r 8) (r 7)) s80 = (put s80 8 (addr (product a idx / stake a))).advancePC := by
    change (put s80 8 (if get s80 7 == 0#64 then 0#64 else get s80 8 / get s80 7)).advancePC = _
    rw [g8,g7,unitDiv fit (divisorLt ok) (divNZ legacy),legacyD legacy]
  obtain ⟨s81,h81,p80,x80,r80,m80⟩ := register ha h80 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 8) (r 8) (r 7)) rfl rfl rfl 8 (by decide) _ cpu80 [] (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80]
  have cpu81 : e.prog.evalInst (.dataProc3 .W64 .UMULH (r 2) (r 8) (r 11) .xzr) s81 = (put s81 2 (addr (penalty a idx / 2^64))).advancePC := by
    change (put s81 2 ((((get s81 8).zeroExtend 128 * (get s81 11).zeroExtend 128) >>> 64).truncate 64)).advancePC = _
    rw [umulh_val,x80,r80 11 (by decide) (by decide),g11,addrVal (divBound fit),addrVal (show 1000000000 < 2^64 by decide),legacyP legacy]
  obtain ⟨s82,h82,p81,x81,r81,m81⟩ := register ha h81 (by decide)
    (op:=.dataProc3 .W64 .UMULH (r 2) (r 8) (r 11) .xzr) rfl rfl rfl 2 (by decide) _ cpu81 [] (Event.mk.injEq .. |>.mpr ⟨h81.pc,h81.sp,rfl,rfl⟩)
  have b82 : s82.mem.read8 = s.mem.read8 := by rw [m81];exact b81
  obtain ⟨s83,h83,p82,m82,r82⟩ := cbnz ha h82 (by decide) (j:=97) 2 (60)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ penalty a idx)
    (by rw [x81];exact penaltyHigh a legacy fit)
  have b83 : s83.mem.read8 = s.mem.read8 := by rw [m82];exact b82
  exact ⟨_,
    h83,
    ((p80.join p81).join p82),
    b83,
    (by rw [r82 3, r81 3 (by decide) (by decide), r80 3 (by decide) (by decide), g3]),
    (by rw [r82 1, r81 1 (by decide) (by decide), r80 1 (by decide) (by decide), g1]),
    (by rw [r82 4, r81 4 (by decide) (by decide), r80 4 (by decide) (by decide), g4]),
    (by rw [r82 0, r81 0 (by decide) (by decide), r80 0 (by decide) (by decide), g0]),
    (by rw [r82 5, r81 5 (by decide) (by decide), r80 5 (by decide) (by decide), g5]),
    (by rw [r82 6, r81 6 (by decide) (by decide), r80 6 (by decide) (by decide), g6]),
    (by rw [r82 7, r81 7 (by decide) (by decide), r80 7 (by decide) (by decide), g7]),
    (by rw [r82 11, r81 11 (by decide) (by decide), r80 11 (by decide) (by decide), g11]),
    (by rw [r82 8, r81 8 (by decide) (by decide), x80])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
