import LanternProofs.StoreResizeArithmetic
import LanternProofs.ARM64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def offsetLog (e : Env) (_a : Args) : List Event := [
    ev e 11,
    ev e 12,
    ev e 13]


theorem runOffset (ha : admitted e m a) (_he : Entry m a)
    (small : allocated a < 2^64)
    (h : Ready e 11 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g4 : get s 4 = addr (a.nodes))
    (g8 : get s 8 = addr (nodeStride a.preset)) :
    ∃ t, Ready e (if 2^64 ≤ offsetOf a then 103 else 14) t ∧
      Segment e s t (offsetLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) := by
  let s11 := s
  have h11 : Ready e 11 s11 := h
  have b11 : s11.mem.read8 = s.mem.read8 := rfl
  have cpu11 : e.prog.evalInst (.dataProc3 .W64 .MADD (r 6) (r 4) (r 8) .xzr) s11 = (put s11 6 (addr (allocated a))).advancePC := by
    change (put s11 6 (0#64 + get s11 4 * get s11 8)).advancePC = _
    rw [BitVec.zero_add,g4,g8,← BitVec.ofNat_mul];rfl
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=.dataProc3 .W64 .MADD (r 6) (r 4) (r 8) .xzr) rfl rfl rfl 6 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11]

  let ps := (AddWithCarry64 (get s12 6) ((addr 2224)) false).2
  let s13 := ((put s12 6 (addr (offsetOf a))).setPState ps).advancePC
  have g6next : get s12 6 = addr (allocated a) := x11
  have cpu : e.prog.evalInst (immOp .ADDS 6 6 2224) s12 = s13 := by
    have z : get s12 6 + (addr 2224) = addr (offsetOf a) := by
      rw [g6next];exact (BitVec.ofNat_add _ _).symm
    simp [s13,ps,immOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    change ((put s12 6 (get s12 6 + addr 2224)).setPState _).advancePC = _
    rw [z]
  have r12 (j : Nat) (hj : j < 31) (ne : j ≠ 6) : get s13 j = get s12 j := by
    change get (put s12 6 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h13 : Ready e 13 s13 :=
    ⟨forward (s:=(put s12 6 (addr (offsetOf a))).setPState ps) h12.pc,h12.running,h12.sp,⟨h12.vectors.1,h12.vectors.2⟩,
      fun j l r => (r12 j (by omega) (by omega)).trans (h12.saved j l r),h12.stable⟩
  have p12 := one ha h12 (by decide) (op:=immOp .ADDS 6 6 2224) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have m12 : s13.mem.read8 = s12.mem.read8 := rfl
  have x12 : get s13 6 = addr (offsetOf a) := by
    change get (put s12 6 _) 6 = _
    apply getPutSame
    decide
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  obtain ⟨s14,h14,p13,m13,r13⟩ := branch ha h13 (by decide) (j:=103) .CS 360
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ offsetOf a)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,g6next,addrVal small,decide_eq_true_eq];rfl)
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  exact ⟨_,
    h14,
    ((p11.join p12).join p13),
    b14,
    (by rw [r13 0, r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), g0]),
    (by rw [r13 2, r12 2 (by decide) (by decide), r11 2 (by decide) (by decide), g2]),
    (by rw [r13 5, r12 5 (by decide) (by decide), r11 5 (by decide) (by decide), g5]),
    (by rw [r13 6, x12]),
    (by rw [r13 8, r12 8 (by decide) (by decide), r11 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.StoreCopy
