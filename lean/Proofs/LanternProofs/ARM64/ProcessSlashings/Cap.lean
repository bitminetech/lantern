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
def capLog (e : Env) (_a : Args) : List Event := [
    ev e 46,
    ev e 47,
    ev e 48]


theorem runCap (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (h : Ready e 46 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g8 : get s 8 = addr (raw a))
    (g6 : get s 6 = addr (factor a.preset a.fork)) :
    ∃ t, Ready e (if scaled a < stake a then 50 else 49) t ∧
      Segment e s t (capLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 8 = addr (scaled a) := by
  let s46 := s
  have h46 : Ready e 46 s46 := h
  have b46 : s46.mem.read8 = s.mem.read8 := rfl
  have cpu46 : e.prog.evalInst (.dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr) s46 = (put s46 8 (addr (scaled a))).advancePC := by
    change (put s46 8 (0#64 + get s46 8 * get s46 6)).advancePC = _
    rw [BitVec.zero_add,g8,g6,← BitVec.ofNat_mul];rfl
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := register ha h46 (by decide)
    (op:=.dataProc3 .W64 .MADD (r 8) (r 8) (r 6) .xzr) rfl rfl rfl 8 (by decide) _ cpu46 [] (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46]
  obtain ⟨s48,h48,p47,flags47,m47,r47⟩ := compareStep ha h47 (by decide) 8 7 rfl
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  obtain ⟨s49,h49,p48,m48,r48⟩ := branch ha h48 (by decide) (j:=50) .CC 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (scaled a < stake a)
    (by rw [flags47,subZero,x46,r46 7 (by decide) (by decide),g7,addrVal ok.2,addrVal (stakeLt ok)])
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48];exact b48
  exact ⟨_,
    h49,
    ((p46.join p47).join p48),
    b49,
    (by rw [r48 0, r47 0, r46 0 (by decide) (by decide), g0]),
    (by rw [r48 3, r47 3, r46 3 (by decide) (by decide), g3]),
    (by rw [r48 10, r47 10, r46 10 (by decide) (by decide), g10]),
    (by rw [r48 7, r47 7, r46 7 (by decide) (by decide), g7]),
    (by rw [r48 8, r47 8, x46])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
