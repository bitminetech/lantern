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
def blocksLog (e : Env) (a : Args) : List Event := [
    ev e 0 (rd (a.room) 8),
    ev e 1 (rd (a.room+8) 8),
    ev e 2 (rd (a.store+272) 8),
    ev e 3,
    ev e 4]


theorem runBlocks (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.store))
    (g1 : get s 1 = addr (a.room))
    (g2 : get s 2 = addr (a.out)) :
    ∃ t, Ready e (if a.nodes < a.blocks then 103 else 5) t ∧
      Segment e s t (blocksLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.store) ∧
      get t 2 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 4 = addr (a.nodes) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 4 1 0 (by decide) rfl
    (inRead ha h0 ((roomSpan he).1).fit ((roomSpan he).1).rd)
    (by rw [g1];exact BitVec.add_zero _) (a.nodes) (by rw [b0,orig];exact he.nodes)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := readAt ha h1 (by decide) 5 1 8 (by decide) rfl
    (inRead ha h1 ((roomSpan he).2).fit ((roomSpan he).2).rd)
    (by rw [r0 1 (by decide) (by decide),g1];apply plusAddr (y:=8);omega) (a.validators) (by rw [b1,orig];exact he.validators)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := readAt ha h2 (by decide) 7 0 272 (by decide) rfl
    (inRead ha h2 (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).rd)
    (by rw [r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0];apply plusAddr (y:=272);omega) (a.blocks) (by rw [b2,orig];exact he.blocks)
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,flags3,m3,r3⟩ := compareStep ha h3 (by decide) 4 7 rfl
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,m4,r4⟩ := branch ha h4 (by decide) (j:=103) .CC 396
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.nodes < a.blocks)
    (by rw [flags3,subZero,r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),x0,x2,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (by have := bounds he;omega : a.blocks < 2^64)])
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4];exact b4
  exact ⟨_,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    b5,
    (by rw [r4 0, r3 0, r2 0 (by decide) (by decide), r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r4 2, r3 2, r2 2 (by decide) (by decide), r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r4 5, r3 5, r2 5 (by decide) (by decide), x1]),
    (by rw [r4 4, r3 4, r2 4 (by decide) (by decide), r1 4 (by decide) (by decide), x0])⟩

end Lantern.Proofs.ARM64.StoreCopy
