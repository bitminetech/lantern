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

def add3Log (e : Env) (a : Args) : List Event := [
    ev e 91 (rd (cell a 6) 8),
    ev e 92,
    ev e 93]


theorem runAdd3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 91 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (src))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if 2^64 ≤ (a.words 6).toNat+1 then 145 else 94) t ∧
      Segment e s t (add3Log e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (src) ∧
      get t 2 = addr (pick a) ∧
      get t 3 = addr ((a.words 6).toNat+1) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s91 := s
  have h91 : Ready e 91 s91 := h
  have b91 : s91.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s92,h92,p91,x91,r91,m91⟩ := readAt ha h91 (by decide) 3 7 48 (by decide) rfl
    (inRead ha h91 (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=48);unfold cell;omega) ((a.words 6).toNat) (by rw [b91,orig];exact he.words 6 (by decide))
  have b92 : s92.mem.read8 = s.mem.read8 := by rw [m91]

  let ps := (AddWithCarry64 (get s92 3) (addr 1) false).2
  let s93 := ((put s92 3 (addr ((a.words 6).toNat+1))).setPState ps).advancePC
  have cpu : e.prog.evalInst (.addSubImm .W64 .ADDS (r 3) (r 3) 0x1 false) s92 = s93 := by
    have z : get s92 3 + (addr 1) = addr ((a.words 6).toNat+1) := by
      rw [x91];exact plusAddr ((a.words 6).toNat) (1) ((a.words 6).toNat+1) (by rfl)
    unfold s93 ps
    rw [← z]
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
  have r92 (k : Nat) (hk : k < 31) (ne : k ≠ 3) : get s93 k = get s92 k := by
    change get (put s92 3 _) k = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h93 : Ready e 93 s93 :=
    ⟨forward (s:=(put s92 3 (addr ((a.words 6).toNat+1))).setPState ps) h92.pc,h92.running,h92.sp,
      fun k l r => (r92 k (by omega) (by omega)).trans (h92.saved k l r),h92.stable⟩
  have p92 := one ha h92 (by decide) (op:=.addSubImm .W64 .ADDS (r 3) (r 3) 0x1 false) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have m92 : s93.mem.read8 = s92.mem.read8 := rfl
  have x92 : get s93 3 = addr ((a.words 6).toNat+1) := by
    change get (put s92 3 _) 3 = _
    apply getPutSame
    decide
  have b93 : s93.mem.read8 = s.mem.read8 := by rw [m92];exact b92
  obtain ⟨s94,h94,p93,m93,r93⟩ := branch ha h93 (by decide) (j:=145) .CS 208
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ (a.words 6).toNat+1)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,x91,addrVal (a.words 6).toNat_lt,addrVal (show 1 < 2^64 by decide),decide_eq_true_eq])
  have b94 : s94.mem.read8 = s.mem.read8 := by rw [m93];exact b93
  exact ⟨_,
    h94,
    ((p91.join p92).join p93),
    b94,
    (by rw [r93 0, r92 0 (by decide) (by decide), r91 0 (by decide) (by decide), g0]),
    (by rw [r93 1, r92 1 (by decide) (by decide), r91 1 (by decide) (by decide), g1]),
    (by rw [r93 2, r92 2 (by decide) (by decide), r91 2 (by decide) (by decide), g2]),
    (by rw [r93 3, x92]),
    (by rw [r93 4, r92 4 (by decide) (by decide), r91 4 (by decide) (by decide), g4]),
    (by rw [r93 5, r92 5 (by decide) (by decide), r91 5 (by decide) (by decide), g5]),
    (by rw [r93 6, r92 6 (by decide) (by decide), r91 6 (by decide) (by decide), g6]),
    (by rw [r93 7, r92 7 (by decide) (by decide), r91 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
