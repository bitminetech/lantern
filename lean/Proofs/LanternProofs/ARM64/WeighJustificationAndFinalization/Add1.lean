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

def add1Log (e : Env) (a : Args) : List Event := [
    ev e 69 (rd (cell a 1) 8),
    ev e 70,
    ev e 71]


theorem runAdd1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 69 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if 2^64 ≤ (a.words 1).toNat+2 then 145 else 72) t ∧
      Segment e s t (add1Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 3 = addr ((a.words 1).toNat+2) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s69 := s
  have h69 : Ready e 69 s69 := h
  have b69 : s69.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s70,h70,p69,x69,r69,m69⟩ := readAt ha h69 (by decide) 3 7 8 (by decide) rfl
    (inRead ha h69 (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=8);unfold cell;omega) ((a.words 1).toNat) (by rw [b69,orig];exact he.words 1 (by decide))
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69]

  let ps := (AddWithCarry64 (get s70 3) (addr 2) false).2
  let s71 := ((put s70 3 (addr ((a.words 1).toNat+2))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubImm .W64 .ADDS (r 3) (r 3) 0x2 false) s70 = s71 := by
    have z : get s70 3 + (addr 2) = addr ((a.words 1).toNat+2) := by
      rw [x69];exact plusAddr ((a.words 1).toNat) (2) ((a.words 1).toNat+2) (by rfl)
    unfold s71 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r70 (k : Nat) (hk : k < 31) (ne : k ≠ 3) : get s71 k = get s70 k := by
    change get (put s70 3 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h71 : Ready e 71 s71 :=
    ⟨forward (s:=(put s70 3 (addr ((a.words 1).toNat+2))).setPState ps) h70.pc,h70.running,h70.sp,
      fun k l r => (r70 k (by omega) (by omega)).trans (h70.saved k l r),h70.stable⟩
  have p70 := one ha h70 (by decide) (op:=.addSubImm .W64 .ADDS (r 3) (r 3) 0x2 false) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have m70 : s71.mem.read8 = s70.mem.read8 := rfl
  have x70 : get s71 3 = addr ((a.words 1).toNat+2) := by
    change get (put s70 3 _) 3 = _
    apply getPutSame
    decide
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70];exact b70
  obtain ⟨s72,h72,p71,m71,r71⟩ := branch ha h71 (by decide) (j:=145) .CS 296
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.words 1).toNat+2)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x69,addrVal (a.words 1).toNat_lt,addrVal (show 2 < 2^64 by decide),decide_eq_true_eq])
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  exact ⟨_,
    h72,
    ((p69.join p70).join p71),
    b72,
    (by rw [r71 0, r70 0 (by decide) (by decide), r69 0 (by decide) (by decide), g0]),
    (by rw [r71 1, r70 1 (by decide) (by decide), r69 1 (by decide) (by decide), g1]),
    (by rw [r71 2, r70 2 (by decide) (by decide), r69 2 (by decide) (by decide), g2]),
    (by rw [r71 3, x70]),
    (by rw [r71 4, r70 4 (by decide) (by decide), r69 4 (by decide) (by decide), g4]),
    (by rw [r71 5, r70 5 (by decide) (by decide), r69 5 (by decide) (by decide), g5]),
    (by rw [r71 6, r70 6 (by decide) (by decide), r69 6 (by decide) (by decide), g6]),
    (by rw [r71 7, r70 7 (by decide) (by decide), r69 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
