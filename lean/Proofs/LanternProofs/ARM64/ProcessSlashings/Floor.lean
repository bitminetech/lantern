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
def floorLog (e : Env) (_a : Args) : List Event := [
    ev e 27,
    ev e 28,
    ev e 29,
    ev e 30]


theorem runFloor (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e 27 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if 1000000000 ≤ acc then 32 else 31) t ∧
      Segment e s t (floorLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (acc) ∧
      get t 8 = addr (1000000000) := by
  let s27 := s
  have h27 : Ready e 27 s27 := h
  have b27 : s27.mem.read8 = s.mem.read8 := rfl
  have cpu27 : e.prog.evalInst (movZ 8 0xca00) s27 = (put s27 8 (addr ((1000000000) % 65536))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := register ha h27 (by decide)
    (op:=movZ 8 0xca00) rfl rfl rfl 8 (by decide) _ cpu27 [] (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27]
  have cpu28 : e.prog.evalInst (.moveWide .W64 .MOVK (r 8) 15258 16) s28 = (put s28 8 (addr (1000000000))).advancePC := by
    change (put s28 8 ((get s28 8 &&& ~~~((0xffff#64) <<< 16)) |||
      ((15258 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x27];rfl
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := register ha h28 (by decide)
    (op:=.moveWide .W64 .MOVK (r 8) 15258 16) rfl rfl rfl 8 (by decide) _ cpu28 [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  obtain ⟨s30,h30,p29,flags29,m29,r29⟩ := compareStep ha h29 (by decide) 7 8 rfl
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29];exact b29
  obtain ⟨s31,h31,p30,m30,r30⟩ := branch ha h30 (by decide) (j:=32) .CS 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (1000000000 ≤ acc)
    (by rw [flags29];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r28 7 (by decide) (by decide),r27 7 (by decide) (by decide),g7,x28,addrVal small,addrVal (show 1000000000 < 2^64 by decide)])
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  exact ⟨_,
    h31,
    (((p27.join p28).join p29).join p30),
    b31,
    (by rw [r30 0, r29 0, r28 0 (by decide) (by decide), r27 0 (by decide) (by decide), g0]),
    (by rw [r30 3, r29 3, r28 3 (by decide) (by decide), r27 3 (by decide) (by decide), g3]),
    (by rw [r30 10, r29 10, r28 10 (by decide) (by decide), r27 10 (by decide) (by decide), g10]),
    (by rw [r30 7, r29 7, r28 7 (by decide) (by decide), r27 7 (by decide) (by decide), g7]),
    (by rw [r30 8, r29 8, x28])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
