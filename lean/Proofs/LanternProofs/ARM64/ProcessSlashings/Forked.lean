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
def forkedLog (e : Env) (_a : Args) : List Event := [
    ev e 78,
    ev e 79]


theorem runForked (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (h : Ready e 78 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000))
    (g8 : get s 8 = addr ((a.effective idx).toNat / 1000000000)) :
    ∃ t, Ready e (if modern a.fork = true then 84 else 80) t ∧
      Segment e s t (forkedLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      get t 8 = addr (product a idx) := by
  let s78 := s
  have h78 : Ready e 78 s78 := h
  have b78 : s78.mem.read8 = s.mem.read8 := rfl
  have cpu78 : e.prog.evalInst (.dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr) s78 = (put s78 8 (addr (product a idx))).advancePC := by
    change (put s78 8 (0#64 + get s78 8 * get s78 6)).advancePC = _
    rw [BitVec.zero_add,g8,g6,← BitVec.ofNat_mul];rfl
  obtain ⟨s79,h79,p78,x78,r78,m78⟩ := register ha h78 (by decide)
    (op:=.dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr) rfl rfl rfl 8 (by decide) _ cpu78 [] (Event.mk.injEq .. |>.mpr ⟨h78.pc,h78.sp,rfl,rfl⟩)
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78]
  obtain ⟨s80,h80,p79,m79,r79⟩ := cbz ha h79 (by decide) (j:=84) 7 (20)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (modern a.fork = true)
    (by rw [r78 7 (by decide) (by decide),g7];exact divisorZero a ok)
  have b80 : s80.mem.read8 = s.mem.read8 := by rw [m79];exact b79
  exact ⟨_,
    h80,
    (p78.join p79),
    b80,
    (by rw [r79 3, r78 3 (by decide) (by decide), g3]),
    (by rw [r79 1, r78 1 (by decide) (by decide), g1]),
    (by rw [r79 4, r78 4 (by decide) (by decide), g4]),
    (by rw [r79 0, r78 0 (by decide) (by decide), g0]),
    (by rw [r79 5, r78 5 (by decide) (by decide), g5]),
    (by rw [r79 6, r78 6 (by decide) (by decide), g6]),
    (by rw [r79 7, r78 7 (by decide) (by decide), g7]),
    (by rw [r79 11, r78 11 (by decide) (by decide), g11]),
    (by rw [r79 8, x78])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
