import LanternProofs.PayloadIndexArithmetic
import LanternProofs.ARM64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def nextLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : List Event := [
    ev e 33,
    ev e 34,
    ev e 35,
    ev e 36]


theorem runNext (ha : admitted e m a) (he : Entry m a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (h : Ready e 33 s)
    (g0 : get s 0 = addr (seat a (pos a j k)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a j k+1)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j))
    (g4 : get s 4 = addr (mask a j k))
    (g5 : get s 5 = addr (bits a.preset - k)) :
    ∃ t, Ready e (if k+1 < bits a.preset then 28 else 37) t ∧
      Segment e s t (nextLog e a j k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (seat a (pos a j k+1)) ∧
      get t 1 = addr (maskAddr a j) ∧
      get t 2 = addr (cell a (selected a (pos a j k+1)).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset - j) ∧
      get t 4 = addr (mask a j (k+1)) ∧
      get t 5 = addr (bits a.preset-(k+1)) := by
  let s33 := s
  have h33 : Ready e 33 s33 := h
  have b33 : s33.mem.read8 = s.mem.read8 := rfl
  have cpu33 : e.prog.evalInst (immOp .ADD 0 0 0x8) s33 = (put s33 0 (addr (seat a (pos a j k+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g0];exact congrArg (fun w => (put s33 0 w).advancePC) (plusAddr _ 8 _ (by unfold seat;omega))
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op:=immOp .ADD 0 0 0x8) rfl rfl rfl 0 (by decide) _ cpu33 [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33]
  have cpu34 : e.prog.evalInst (.bitfield .W64 .UBFM (r 4) (r 4) 1 63) s34 = (put s34 4 (addr (mask a j (k+1)))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 4) (r 4) 1 63) s34 = (put s34 4 (get s34 4 >>> (1:Nat))).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,r33 4 (by decide) (by decide),g4];exact congrArg (fun w => (put s34 4 w).advancePC) (shiftMask he hj k)
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := register ha h34 (by decide)
    (op:=.bitfield .W64 .UBFM (r 4) (r 4) 1 63) rfl rfl rfl 4 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  have cpu35 : e.prog.evalInst (immOp .SUB 5 5 0x1) s35 = (put s35 5 (addr (bits a.preset-(k+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 5 5 1) s35 = (put s35 5 (get s35 5 - 1)).advancePC := by
      change (put s35 5 (AddWithCarry64 (get s35 5) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r34 5 (by decide) (by decide),r33 5 (by decide) (by decide),g5,decLeft hk]
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := register ha h35 (by decide)
    (op:=immOp .SUB 5 5 0x1) rfl rfl rfl 5 (by decide) _ cpu35 [] (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  obtain ⟨s37,h37,p36,m36,r36⟩ := cbnz ha h36 (by decide) (j:=28) 5 (-32)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (k+1 < bits a.preset)
    (by rw [x35];exact nonzero hk (by cases a.preset <;> decide))
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36];exact b36
  exact ⟨_,
    h37,
    (((p33.join p34).join p35).join p36),
    b37,
    (by rw [r36 0, r35 0 (by decide) (by decide), r34 0 (by decide) (by decide), x33]),
    (by rw [r36 1, r35 1 (by decide) (by decide), r34 1 (by decide) (by decide), r33 1 (by decide) (by decide), g1]),
    (by rw [r36 2, r35 2 (by decide) (by decide), r34 2 (by decide) (by decide), r33 2 (by decide) (by decide), g2]),
    (by rw [r36 3, r35 3 (by decide) (by decide), r34 3 (by decide) (by decide), r33 3 (by decide) (by decide), g3]),
    (by rw [r36 6, r35 6 (by decide) (by decide), r34 6 (by decide) (by decide), r33 6 (by decide) (by decide), g6]),
    (by rw [r36 4, r35 4 (by decide) (by decide), x34]),
    (by rw [r36 5, x35])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
