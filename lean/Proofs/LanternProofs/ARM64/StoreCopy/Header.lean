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
def headerLog (e : Env) (a : Args) : List Event := [
    ev e 14 (rd (a.out) 8),
    ev e 15,
    ev e 16]


theorem runHeader (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (small : offsetOf a < 2^64)
    (h : Ready e 14 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (g8 : get s 8 = addr (nodeStride a.preset)) :
    ∃ t, Ready e (if a.capacity < offsetOf a then 103 else 17) t ∧
      Segment e s t (headerLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (offsetOf a) ∧
      get t 8 = addr (nodeStride a.preset) ∧
      get t 3 = addr (a.capacity) := by
  let s14 := s
  have h14 : Ready e 14 s14 := h
  have b14 : s14.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := readAt ha h14 (by decide) 3 2 0 (by decide) rfl
    (inRead ha h14 (headerSpan he).fit (headerSpan he).rd)
    (by rw [g2];exact BitVec.add_zero _) (a.capacity) (by rw [b14,orig];exact he.capacity)
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14]
  obtain ⟨s16,h16,p15,flags15,m15,r15⟩ := compareStep ha h15 (by decide) 3 6 rfl
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15];exact b15
  obtain ⟨s17,h17,p16,m16,r16⟩ := branch ha h16 (by decide) (j:=103) .CC 348
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.capacity < offsetOf a)
    (by rw [flags15,subZero,x14,r14 6 (by decide) (by decide),g6,addrVal (by have := bounds he;omega : a.capacity < 2^64),addrVal small])
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  exact ⟨_,
    h17,
    ((p14.join p15).join p16),
    b17,
    (by rw [r16 0, r15 0, r14 0 (by decide) (by decide), g0]),
    (by rw [r16 2, r15 2, r14 2 (by decide) (by decide), g2]),
    (by rw [r16 5, r15 5, r14 5 (by decide) (by decide), g5]),
    (by rw [r16 6, r15 6, r14 6 (by decide) (by decide), g6]),
    (by rw [r16 8, r15 8, r14 8 (by decide) (by decide), g8]),
    (by rw [r16 3, r15 3, x14])⟩

end Lantern.Proofs.ARM64.StoreCopy
