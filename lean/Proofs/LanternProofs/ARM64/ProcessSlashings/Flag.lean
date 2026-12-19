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
def flagLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 68 (rd (record a idx+88) 8),
    ev e 69,
    ev e 70]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (record a idx+88) = flagWord m a idx)
    (hi : idx < a.validators)
    (h : Ready e 68 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (if slashed a idx = false then 90 else 71) t ∧
      Segment e s t (flagLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  let s68 := s
  have h68 : Ready e 68 s68 := h
  have b68 : s68.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s69,h69,p68,x68,r68,m68⟩ := readAt ha h68 (by decide) 8 1 88 (by decide) rfl
    (inRead ha h68 (itemSpan he hi (off:=88) (by decide) (by decide)).fit (itemSpan he hi (off:=88) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=88);omega) (flagWord m a idx) (by rw [b68];exact load)
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68]
  have cpu69 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) 8 7) s69 = (put s69 8 (addr (72057594037927936*(flagWord m a idx)))).advancePC := by
    change (put s69 8 (get s69 8 <<< (56:Nat))).advancePC = _
    rw [x68,leftShift,Nat.mul_comm]
  obtain ⟨s70,h70,p69,x69,r69,m69⟩ := register ha h69 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) 8 7) rfl rfl rfl 8 (by decide) _ cpu69 [] (Event.mk.injEq .. |>.mpr ⟨h69.pc,h69.sp,rfl,rfl⟩)
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69];exact b69
  obtain ⟨s71,h71,p70,m70,r70⟩ := cbz ha h70 (by decide) (j:=90) 8 (80)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (slashed a idx = false)
    (by rw [x69];exact flagShift he hi)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70];exact b70
  exact ⟨_,
    h71,
    ((p68.join p69).join p70),
    b71,
    (by rw [r70 3, r69 3 (by decide) (by decide), r68 3 (by decide) (by decide), g3]),
    (by rw [r70 1, r69 1 (by decide) (by decide), r68 1 (by decide) (by decide), g1]),
    (by rw [r70 4, r69 4 (by decide) (by decide), r68 4 (by decide) (by decide), g4]),
    (by rw [r70 0, r69 0 (by decide) (by decide), r68 0 (by decide) (by decide), g0]),
    (by rw [r70 5, r69 5 (by decide) (by decide), r68 5 (by decide) (by decide), g5]),
    (by rw [r70 6, r69 6 (by decide) (by decide), r68 6 (by decide) (by decide), g6]),
    (by rw [r70 7, r69 7 (by decide) (by decide), r68 7 (by decide) (by decide), g7]),
    (by rw [r70 11, r69 11 (by decide) (by decide), r68 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
