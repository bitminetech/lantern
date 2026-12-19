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
def productLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 74 (rd (record a idx+80) 8),
    ev e 75,
    ev e 76,
    ev e 77]


theorem runProduct (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (record a idx+80) = (a.effective idx).toNat)
    (hi : idx < a.validators)
    (ok : safe a)
    (h : Ready e 74 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (if 2^64 ≤ product a idx then 97 else 78) t ∧
      Segment e s t (productLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      get t 8 = addr ((a.effective idx).toNat / 1000000000) := by
  let s74 := s
  have h74 : Ready e 74 s74 := h
  have b74 : s74.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s75,h75,p74,x74,r74,m74⟩ := readAt ha h74 (by decide) 8 1 80 (by decide) rfl
    (inRead ha h74 (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=80);omega) ((a.effective idx).toNat) (by rw [b74];exact load)
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74]
  have cpu75 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 8) (r 8) (r 11)) s75 = (put s75 8 (addr ((a.effective idx).toNat / 1000000000))).advancePC := by
    change (put s75 8 (if get s75 11 == 0#64 then 0#64 else get s75 8 / get s75 11)).advancePC = _
    rw [x74,r74 11 (by decide) (by decide),g11,unitDiv (a.effective idx).toNat_lt (show 1000000000 < 2^64 by decide) (by decide : (1000000000:Nat) ≠ 0)]
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := register ha h75 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 8) (r 8) (r 11)) rfl rfl rfl 8 (by decide) _ cpu75 [] (Event.mk.injEq .. |>.mpr ⟨h75.pc,h75.sp,rfl,rfl⟩)
  have b76 : s76.mem.read8 = s.mem.read8 := by rw [m75];exact b75
  have cpu76 : e.prog.evalInst (.dataProc3 .W64 .UMULH (r 2) (r 8) (r 6) .xzr) s76 = (put s76 2 (addr (product a idx / 2^64))).advancePC := by
    change (put s76 2 ((((get s76 8).zeroExtend 128 * (get s76 6).zeroExtend 128) >>> 64).truncate 64)).advancePC = _
    rw [umulh_val,x75,r75 6 (by decide) (by decide),r74 6 (by decide) (by decide),g6,addrVal (unitsLt a idx),addrVal (rateLt ok)];rfl
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := register ha h76 (by decide)
    (op:=.dataProc3 .W64 .UMULH (r 2) (r 8) (r 6) .xzr) rfl rfl rfl 2 (by decide) _ cpu76 [] (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76];exact b76
  obtain ⟨s78,h78,p77,m77,r77⟩ := cbnz ha h77 (by decide) (j:=97) 2 (80)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ product a idx)
    (by rw [x76];exact productHigh a ok idx)
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  exact ⟨_,
    h78,
    (((p74.join p75).join p76).join p77),
    b78,
    (by rw [r77 3, r76 3 (by decide) (by decide), r75 3 (by decide) (by decide), r74 3 (by decide) (by decide), g3]),
    (by rw [r77 1, r76 1 (by decide) (by decide), r75 1 (by decide) (by decide), r74 1 (by decide) (by decide), g1]),
    (by rw [r77 4, r76 4 (by decide) (by decide), r75 4 (by decide) (by decide), r74 4 (by decide) (by decide), g4]),
    (by rw [r77 0, r76 0 (by decide) (by decide), r75 0 (by decide) (by decide), r74 0 (by decide) (by decide), g0]),
    (by rw [r77 5, r76 5 (by decide) (by decide), r75 5 (by decide) (by decide), r74 5 (by decide) (by decide), g5]),
    (by rw [r77 6, r76 6 (by decide) (by decide), r75 6 (by decide) (by decide), r74 6 (by decide) (by decide), g6]),
    (by rw [r77 7, r76 7 (by decide) (by decide), r75 7 (by decide) (by decide), r74 7 (by decide) (by decide), g7]),
    (by rw [r77 11, r76 11 (by decide) (by decide), r75 11 (by decide) (by decide), r74 11 (by decide) (by decide), g11]),
    (by rw [r77 8, r76 8 (by decide) (by decide), x75])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
