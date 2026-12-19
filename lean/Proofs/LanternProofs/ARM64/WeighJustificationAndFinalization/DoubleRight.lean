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

def doublerightLog (e : Env) (a : Args) : List Event := [
    ev e 34 (rd (a.currPtr) 8),
    ev e 35,
    ev e 36,
    ev e 37]


theorem runDoubleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 34 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (prevPick a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if 2^64 ≤ (a.right.toNat+a.right.toNat) then 145 else 38) t ∧
      Segment e s t (doublerightLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (prevPick a) ∧
      get t 3 = addr (a.right.toNat) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (before a) ∧
      get t 7 = addr (header a) ∧
      get t 8 = addr ((a.right.toNat+a.right.toNat)) := by
  let s34 := s
  have h34 : Ready e 34 s34 := h
  have b34 : s34.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := readAt ha h34 (by decide) 3 3 0 (by decide) rfl
    (inRead ha h34 (currSpan he).fit (currSpan he).rd)
    (by rw [g3];apply plusAddr (y:=0);omega) (a.right.toNat) (by rw [b34,orig];exact he.right)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34]
  have cpu35 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 3) .LSL 0) s35 = (put s35 8 (addr (a.right.toNat))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 3) .LSL 0) s35 = (put s35 8 (get s35 3)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s35.readReg64 .xzr = 0#64 from rfl]
    rw [mv,x34]
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := register ha h35 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 3) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu35 [] (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35

  let ps := (AddWithCarry64 (get s36 8) (get s36 3) false).2
  let s37 := ((put s36 8 (addr ((a.right.toNat+a.right.toNat)))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubShift .W64 .ADDS (r 8) (r 8) (r 3) .LSL 0) s36 = s37 := by
    have z : get s36 8 + (get s36 3) = addr ((a.right.toNat+a.right.toNat)) := by
      rw [x35,r35 3 (by decide) (by decide),x34];exact plusAddr (a.right.toNat) (a.right.toNat) ((a.right.toNat+a.right.toNat)) (by rfl)
    unfold s37 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r36 (k : Nat) (hk : k < 31) (ne : k ≠ 8) : get s37 k = get s36 k := by
    change get (put s36 8 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h37 : Ready e 37 s37 :=
    ⟨forward (s:=(put s36 8 (addr ((a.right.toNat+a.right.toNat)))).setPState ps) h36.pc,h36.running,h36.sp,
      fun k l r => (r36 k (by omega) (by omega)).trans (h36.saved k l r),h36.stable⟩
  have p36 := one ha h36 (by decide) (op:=.addSubShift .W64 .ADDS (r 8) (r 8) (r 3) .LSL 0) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have m36 : s37.mem.read8 = s36.mem.read8 := rfl
  have x36 : get s37 8 = addr ((a.right.toNat+a.right.toNat)) := by
    change get (put s36 8 _) 8 = _
    apply getPutSame
    decide
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36];exact b36
  obtain ⟨s38,h38,p37,m37,r37⟩ := branch ha h37 (by decide) (j:=145) .CS 432
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.right.toNat+a.right.toNat))
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x35,r35 3 (by decide) (by decide),x34,addrVal a.right.toNat_lt,decide_eq_true_eq])
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  exact ⟨_,
    h38,
    (((p34.join p35).join p36).join p37),
    b38,
    (by rw [r37 0, r36 0 (by decide) (by decide), r35 0 (by decide) (by decide), r34 0 (by decide) (by decide), g0]),
    (by rw [r37 1, r36 1 (by decide) (by decide), r35 1 (by decide) (by decide), r34 1 (by decide) (by decide), g1]),
    (by rw [r37 2, r36 2 (by decide) (by decide), r35 2 (by decide) (by decide), r34 2 (by decide) (by decide), g2]),
    (by rw [r37 3, r36 3 (by decide) (by decide), r35 3 (by decide) (by decide), x34]),
    (by rw [r37 4, r36 4 (by decide) (by decide), r35 4 (by decide) (by decide), r34 4 (by decide) (by decide), g4]),
    (by rw [r37 5, r36 5 (by decide) (by decide), r35 5 (by decide) (by decide), r34 5 (by decide) (by decide), g5]),
    (by rw [r37 6, r36 6 (by decide) (by decide), r35 6 (by decide) (by decide), r34 6 (by decide) (by decide), g6]),
    (by rw [r37 7, r36 7 (by decide) (by decide), r35 7 (by decide) (by decide), r34 7 (by decide) (by decide), g7]),
    (by rw [r37 8, x36])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
