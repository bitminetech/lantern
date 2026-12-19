import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def twicetotalLog (e : Env) (a : Args) : List Event := [
    ev e 6 (rd (a.totalPtr) 8),
    ev e 7,
    ev e 8]


theorem runTwiceTotal (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 6 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g8 : get s 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e (if 2^64 ≤ (a.total.toNat+a.total.toNat) then 145 else 9) t ∧
      Segment e s t (twicetotalLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
  let s6 := s
  have h6 : Ready e 6 s6 := h
  have b6 : s6.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := readAt ha h6 (by decide) 1 1 0 (by decide) rfl
    (inRead ha h6 (totalSpan he).fit (totalSpan he).rd)
    (by rw [g1];apply plusAddr (y:=0);omega) (a.total.toNat) (by rw [b6,orig];exact he.total)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6]

  let ps := (AddWithCarry64 (get s7 1) (get s7 1) false).2
  let s8 := ((put s7 1 (addr ((a.total.toNat+a.total.toNat)))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 1) (r 1) (r 1) .LSL 0) s7 = s8 := by
    have z : get s7 1 + (get s7 1) = addr ((a.total.toNat+a.total.toNat)) := by
      rw [x6];exact plusAddr (a.total.toNat) (a.total.toNat) ((a.total.toNat+a.total.toNat)) (by rfl)
    unfold s8 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r7 (k : Nat) (hk : k < 31) (ne : k ≠ 1) : get s8 k = get s7 k := by
    change get (put s7 1 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h8 : Ready e 8 s8 :=
    ⟨forward (s:=(put s7 1 (addr ((a.total.toNat+a.total.toNat)))).setPState ps) h7.pc,h7.running,h7.sp,
      fun k l r => (r7 k (by omega) (by omega)).trans (h7.saved k l r),h7.stable⟩
  have p7 := one ha h7 (by decide) (op:=.addSubShift .W64 .ADDS (r 1) (r 1) (r 1) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have m7 : s8.mem.read8 = s7.mem.read8 := rfl
  have x7 : get s8 1 = addr ((a.total.toNat+a.total.toNat)) := by
    change get (put s7 1 _) 1 = _
    apply getPutSame
    decide
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  obtain ⟨s9,h9,p8,m8,r8⟩ := branch ha h8 (by decide) (j:=145) .CS 548
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.total.toNat+a.total.toNat))
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x6,addrVal a.total.toNat_lt,decide_eq_true_eq])
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8];exact b8
  exact ⟨_,
    h9,
    ((p6.join p7).join p8),
    b9,
    (by rw [r8 0, r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), g0]),
    (by rw [r8 1, x7]),
    (by rw [r8 3, r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), g3]),
    (by rw [r8 4, r7 4 (by decide) (by decide), r6 4 (by decide) (by decide), g4]),
    (by rw [r8 8, r7 8 (by decide) (by decide), r6 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
