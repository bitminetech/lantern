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
def headerLog (e : Env) (a : Args) : List Event := [
    ev e 40,
    ev e 41 (wr (a.out+8) 8)]


theorem runHeader (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (h : Ready e 40 s)
    (g1 : get s 1 = addr (body a))
    (g2 : get s 2 = addr (cell a (signers a).length))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 42 t ∧
      Segment e s t (headerLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+8) 8 (168) ∧
      get t 1 = addr (body a) ∧
      get t 2 = addr (cell a (signers a).length) ∧
      get t 3 = addr (a.out) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : s40.mem.read8 = s.mem.read8 := rfl
  have cpu40 : e.prog.evalInst (movZ 8 0xa8) s40 = (put s40 8 (addr (168))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := register ha h40 (by decide)
    (op:=movZ 8 0xa8) rfl rfl rfl 8 (by decide) _ cpu40 [] (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40]
  obtain ⟨s42,h42,p41,wr41,r41⟩ := publish ha h41 (by decide)
    (fixedSpan he en hit (off:=8) (by decide)).fit (fixedSpan he en hit (off:=8) (by decide)).wr 8 3 8 rfl
    (by rw [r40 3 (by decide) (by decide),g3];apply plusAddr (y:=8);omega) (v:=168) (by decide) (by rw [ite_eq_right (by decide)];exact x40)
  rw [b41] at wr41
  have b42 := wr41
  exact ⟨_,
    h42,
    (p40.join p41),
    b42,
    (by rw [r41 1, r40 1 (by decide) (by decide), g1]),
    (by rw [r41 2, r40 2 (by decide) (by decide), g2]),
    (by rw [r41 3, r40 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
