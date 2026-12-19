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
def loadLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 26 (rd (maskAddr a j) 8),
    ev e 27]


theorem runLoad (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read8)
    (hj : j < groups a.preset)
    (h : Ready e 26 s)
    (g0 : get s 0 = addr (seat a (pos a j 0)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a j 0)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j)) :
    ∃ t, Ready e 28 t ∧
      Segment e s t (loadLog e a j) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (seat a (pos a j 0)) ∧
      get t 1 = addr (maskAddr a j) ∧
      get t 2 = addr (cell a (selected a (pos a j 0)).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset - j) ∧
      get t 4 = addr (a.masks j) ∧
      get t 5 = addr (bits a.preset) := by
  let s26 := s
  have h26 : Ready e 26 s26 := h
  have b26 : s26.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 4 1 0 (by decide) rfl
    (inRead ha h26 (maskSpan he hj).fit (maskSpan he hj).rd)
    (by rw [g1];exact BitVec.add_zero _) (a.masks j) (by rw [b26];exact read.readMask he hj)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26]
  have cpu27 : e.prog.evalInst (movZ 5 (if a.preset = .mainnet then 64 else 16)) s27 = (put s27 5 (addr (bits a.preset))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := register ha h27 (by decide)
    (op:=movZ 5 (if a.preset = .mainnet then 64 else 16)) rfl rfl rfl 5 (by decide) _ cpu27 [] (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  exact ⟨_,
    h28,
    (p26.join p27),
    b28,
    (by rw [r27 0 (by decide) (by decide), r26 0 (by decide) (by decide), g0]),
    (by rw [r27 1 (by decide) (by decide), r26 1 (by decide) (by decide), g1]),
    (by rw [r27 2 (by decide) (by decide), r26 2 (by decide) (by decide), g2]),
    (by rw [r27 3 (by decide) (by decide), r26 3 (by decide) (by decide), g3]),
    (by rw [r27 6 (by decide) (by decide), r26 6 (by decide) (by decide), g6]),
    (by rw [r27 4 (by decide) (by decide), x26]),
    x27⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
