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
def roomLog (e : Env) (a : Args) : List Event := [
    ev e 0 (rd (a.out) 8),
    ev e 1,
    ev e 2,
    ev e 3]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.vote))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (if a.capacity < need a then 60 else 4) t ∧
      Segment e s t (roomLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.vote) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.out) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 4 3 0 (by decide) rfl
    (inRead ha h0 (headerSpan he).fit (headerSpan he).rd)
    (by rw [g3];exact BitVec.add_zero _) (a.capacity) (by rw [b0,orig];exact he.size)
  have b1 : s1.mem.read8 = s.mem.read8 := by rw [m0]
  have cpu1 : e.prog.evalInst (movZ 5 (if a.preset = .mainnet then 4264 else 296)) s1 = (put s1 5 (addr (need a))).advancePC := by
    rw [movZStep];unfold need;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=movZ 5 (if a.preset = .mainnet then 4264 else 296)) rfl rfl rfl 5 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = s.mem.read8 := by rw [m1];exact b1
  obtain ⟨s3,h3,p2,flags2,m2,r2⟩ := compareStep ha h2 (by decide) 4 5 rfl
  have b3 : s3.mem.read8 = s.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,m3,r3⟩ := branch ha h3 (by decide) (j:=60) .CC 228
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.capacity < need a)
    (by rw [flags2,subZero,r1 4 (by decide) (by decide),x0,x1,addrVal (capacityLt he),addrVal (needLt a)])
  have b4 : s4.mem.read8 = s.mem.read8 := by rw [m3];exact b3
  exact ⟨_,
    h4,
    (((p0.join p1).join p2).join p3),
    b4,
    (by rw [r3 0, r2 0, r1 0 (by decide) (by decide), r0 0 (by decide) (by decide), g0]),
    (by rw [r3 1, r2 1, r1 1 (by decide) (by decide), r0 1 (by decide) (by decide), g1]),
    (by rw [r3 2, r2 2, r1 2 (by decide) (by decide), r0 2 (by decide) (by decide), g2]),
    (by rw [r3 3, r2 3, r1 3 (by decide) (by decide), r0 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
