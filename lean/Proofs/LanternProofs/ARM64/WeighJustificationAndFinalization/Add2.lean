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

def add2Log (e : Env) (a : Args) : List Event := [
    ev e 80 (rd (cell a 6) 8),
    ev e 81,
    ev e 82]


theorem runAdd2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 80 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if 2^64 ≤ (a.words 6).toNat+2 then 145 else 83) t ∧
      Segment e s t (add2Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 3 = addr ((a.words 6).toNat+2) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s80 := s
  have h80 : Ready e 80 s80 := h
  have b80 : s80.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s81,h81,p80,x80,r80,m80⟩ := readAt ha h80 (by decide) 3 7 48 (by decide) rfl
    (inRead ha h80 (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=48);unfold cell;omega) ((a.words 6).toNat) (by rw [b80,orig];exact he.words 6 (by decide))
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80]

  let ps := (AddWithCarry64 (get s81 3) (addr 2) false).2
  let s82 := ((put s81 3 (addr ((a.words 6).toNat+2))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubImm .W64 .ADDS (r 3) (r 3) 0x2 false) s81 = s82 := by
    have z : get s81 3 + (addr 2) = addr ((a.words 6).toNat+2) := by
      rw [x80];exact plusAddr ((a.words 6).toNat) (2) ((a.words 6).toNat+2) (by rfl)
    unfold s82 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r81 (k : Nat) (hk : k < 31) (ne : k ≠ 3) : get s82 k = get s81 k := by
    change get (put s81 3 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h82 : Ready e 82 s82 :=
    ⟨forward (s:=(put s81 3 (addr ((a.words 6).toNat+2))).setPState ps) h81.pc,h81.running,h81.sp,
      fun k l r => (r81 k (by omega) (by omega)).trans (h81.saved k l r),h81.stable⟩
  have p81 := one ha h81 (by decide) (op:=.addSubImm .W64 .ADDS (r 3) (r 3) 0x2 false) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h81.pc,h81.sp,rfl,rfl⟩)
  have m81 : s82.mem.read8 = s81.mem.read8 := rfl
  have x81 : get s82 3 = addr ((a.words 6).toNat+2) := by
    change get (put s81 3 _) 3 = _
    apply getPutSame
    decide
  have b82 : s82.mem.read8 = s.mem.read8 := by rw [m81];exact b81
  obtain ⟨s83,h83,p82,m82,r82⟩ := branch ha h82 (by decide) (j:=145) .CS 252
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.words 6).toNat+2)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x80,addrVal (a.words 6).toNat_lt,addrVal (show 2 < 2^64 by decide),decide_eq_true_eq])
  have b83 : s83.mem.read8 = s.mem.read8 := by rw [m82];exact b82
  exact ⟨_,
    h83,
    ((p80.join p81).join p82),
    b83,
    (by rw [r82 0, r81 0 (by decide) (by decide), r80 0 (by decide) (by decide), g0]),
    (by rw [r82 1, r81 1 (by decide) (by decide), r80 1 (by decide) (by decide), g1]),
    (by rw [r82 2, r81 2 (by decide) (by decide), r80 2 (by decide) (by decide), g2]),
    (by rw [r82 3, x81]),
    (by rw [r82 4, r81 4 (by decide) (by decide), r80 4 (by decide) (by decide), g4]),
    (by rw [r82 5, r81 5 (by decide) (by decide), r80 5 (by decide) (by decide), g5]),
    (by rw [r82 6, r81 6 (by decide) (by decide), r80 6 (by decide) (by decide), g6]),
    (by rw [r82 7, r81 7 (by decide) (by decide), r80 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
