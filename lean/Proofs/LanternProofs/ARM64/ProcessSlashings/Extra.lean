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
def extraLog (e : Env) (_a : Args) : List Event := [
    ev e 83]


theorem runExtra (ha : admitted e m a) (_he : Entry m a)
    (_ok : safe a)
    (_fit : product a idx < 2^64) (legacy : modern a.fork ≠ true)
    (h : Ready e 83 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000))
    (g8 : get s 8 = addr (product a idx / stake a)) :
    ∃ t, Ready e 84 t ∧
      Segment e s t (extraLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      get t 8 = addr (penalty a idx) := by
  let s83 := s
  have h83 : Ready e 83 s83 := h
  have b83 : s83.mem.read8 = s.mem.read8 := rfl
  have cpu83 : e.prog.evalInst (.dataProc3 .W64 .MADD (r 8) (r 8) (r 11) .xzr) s83 = (put s83 8 (addr (penalty a idx))).advancePC := by
    change (put s83 8 (0#64 + get s83 8 * get s83 11)).advancePC = _
    rw [BitVec.zero_add,g8,g11,← BitVec.ofNat_mul,legacyP legacy]
  obtain ⟨s84,h84,p83,x83,r83,m83⟩ := register ha h83 (by decide)
    (op:=.dataProc3 .W64 .MADD (r 8) (r 8) (r 11) .xzr) rfl rfl rfl 8 (by decide) _ cpu83 [] (Event.mk.injEq .. |>.mpr ⟨h83.pc,h83.sp,rfl,rfl⟩)
  have b84 : s84.mem.read8 = s.mem.read8 := by rw [m83]
  exact ⟨_,
    h84,
    p83,
    b84,
    (by rw [r83 3 (by decide) (by decide), g3]),
    (by rw [r83 1 (by decide) (by decide), g1]),
    (by rw [r83 4 (by decide) (by decide), g4]),
    (by rw [r83 0 (by decide) (by decide), g0]),
    (by rw [r83 5 (by decide) (by decide), g5]),
    (by rw [r83 6 (by decide) (by decide), g6]),
    (by rw [r83 7 (by decide) (by decide), g7]),
    (by rw [r83 11 (by decide) (by decide), g11]),
    x83⟩

end Lantern.Proofs.ARM64.ProcessSlashings
