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

def add0Log (e : Env) (a : Args) : List Event := [
    ev e 58 (rd (cell a 1) 8),
    ev e 59,
    ev e 60]


theorem runAdd0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 58 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if 2^64 ≤ (a.words 1).toNat+3 then 145 else 61) t ∧
      Segment e s t (add0Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 3 = addr ((a.words 1).toNat+3) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := readAt ha h58 (by decide) 3 7 8 (by decide) rfl
    (inRead ha h58 (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=8);unfold cell;omega) ((a.words 1).toNat) (by rw [b58,orig];exact he.words 1 (by decide))
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58]

  let ps := (AddWithCarry64 (get s59 3) (addr 3) false).2
  let s60 := ((put s59 3 (addr ((a.words 1).toNat+3))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubImm .W64 .ADDS (r 3) (r 3) 0x3 false) s59 = s60 := by
    have z : get s59 3 + (addr 3) = addr ((a.words 1).toNat+3) := by
      rw [x58];exact plusAddr ((a.words 1).toNat) (3) ((a.words 1).toNat+3) (by rfl)
    unfold s60 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r59 (k : Nat) (hk : k < 31) (ne : k ≠ 3) : get s60 k = get s59 k := by
    change get (put s59 3 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h60 : Ready e 60 s60 :=
    ⟨forward (s:=(put s59 3 (addr ((a.words 1).toNat+3))).setPState ps) h59.pc,h59.running,h59.sp,
      fun k l r => (r59 k (by omega) (by omega)).trans (h59.saved k l r),h59.stable⟩
  have p59 := one ha h59 (by decide) (op:=.addSubImm .W64 .ADDS (r 3) (r 3) 0x3 false) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have m59 : s60.mem.read8 = s59.mem.read8 := rfl
  have x59 : get s60 3 = addr ((a.words 1).toNat+3) := by
    change get (put s59 3 _) 3 = _
    apply getPutSame
    decide
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  obtain ⟨s61,h61,p60,m60,r60⟩ := branch ha h60 (by decide) (j:=145) .CS 340
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.words 1).toNat+3)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x58,addrVal (a.words 1).toNat_lt,addrVal (show 3 < 2^64 by decide),decide_eq_true_eq])
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  exact ⟨_,
    h61,
    ((p58.join p59).join p60),
    b61,
    (by rw [r60 0, r59 0 (by decide) (by decide), r58 0 (by decide) (by decide), g0]),
    (by rw [r60 1, r59 1 (by decide) (by decide), r58 1 (by decide) (by decide), g1]),
    (by rw [r60 2, r59 2 (by decide) (by decide), r58 2 (by decide) (by decide), g2]),
    (by rw [r60 3, x59]),
    (by rw [r60 4, r59 4 (by decide) (by decide), r58 4 (by decide) (by decide), g4]),
    (by rw [r60 5, r59 5 (by decide) (by decide), r58 5 (by decide) (by decide), g5]),
    (by rw [r60 6, r59 6 (by decide) (by decide), r58 6 (by decide) (by decide), g6]),
    (by rw [r60 7, r59 7 (by decide) (by decide), r58 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
