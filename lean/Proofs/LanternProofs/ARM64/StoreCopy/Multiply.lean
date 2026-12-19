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
def multiplyLog (e : Env) (_a : Args) : List Event := [
    ev e 8,
    ev e 9,
    ev e 10]


theorem runMultiply (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 8 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g4 : get s 4 = addr (a.nodes)) :
    ∃ t, Ready e (if 2^64 ≤ allocated a then 103 else 11) t ∧
      Segment e s t (multiplyLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 4 = addr (a.nodes) ∧
      get t 8 = addr (nodeStride a.preset) := by
  let s8 := s
  have h8 : Ready e 8 s8 := h
  have b8 : s8.mem.read8 = s.mem.read8 := rfl
  have cpu8 : e.prog.evalInst (movZ 8 (if a.preset = .mainnet then 576 else 328)) s8 = (put s8 8 (addr (nodeStride a.preset))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op:=movZ 8 (if a.preset = .mainnet then 576 else 328)) rfl rfl rfl 8 (by decide) _ cpu8 [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8]
  have cpu9 : e.prog.evalInst (.dataProc3 .W64 .UMULH (r 7) (r 4) (r 8) .xzr) s9 = (put s9 7 (addr (allocated a / 2^64))).advancePC := by
    change (put s9 7 ((((get s9 4).zeroExtend 128 * (get s9 8).zeroExtend 128) >>> 64).truncate 64)).advancePC = _
    rw [umulh_val,r8 4 (by decide) (by decide),g4,x8,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (strideLt a)];rfl
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=.dataProc3 .W64 .UMULH (r 7) (r 4) (r 8) .xzr) rfl rfl rfl 7 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9];exact b9
  obtain ⟨s11,h11,p10,m10,r10⟩ := cbnz ha h10 (by decide) (j:=103) 7 (372)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ allocated a)
    (by rw [x9];exact highZero he)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  exact ⟨_,
    h11,
    ((p8.join p9).join p10),
    b11,
    (by rw [r10 0, r9 0 (by decide) (by decide), r8 0 (by decide) (by decide), g0]),
    (by rw [r10 2, r9 2 (by decide) (by decide), r8 2 (by decide) (by decide), g2]),
    (by rw [r10 5, r9 5 (by decide) (by decide), r8 5 (by decide) (by decide), g5]),
    (by rw [r10 4, r9 4 (by decide) (by decide), r8 4 (by decide) (by decide), g4]),
    (by rw [r10 8, r9 8 (by decide) (by decide), x8])⟩

end Lantern.Proofs.ARM64.StoreCopy
