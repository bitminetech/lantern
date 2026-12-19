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
def forkLog (e : Env) (a : Args) : List Event := [
    ev e 4 (rd (body a+32) 8),
    ev e 5 (rd (a.state+48) 8),
    ev e 6 (rd (a.config+112) 8),
    ev e 7,
    ev e 8,
    ev e 9,
    ev e 10]


theorem runFork (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 4 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.vote))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (if epoch a < a.forkEpoch then 62 else 11) t ∧
      Segment e s t (forkLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.vote) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (a.requested) ∧
      get t 5 = addr (nowEpoch a) ∧
      get t 7 = addr (epoch a) := by
  let s4 := s
  have h4 : Ready e 4 s4 := h
  have b4 : s4.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := readAt ha h4 (by decide) 4 1 (if a.preset = .mainnet then 96 else 40) (by decide) (by change Lantern.ARM64.ForkDataRoot.field 4 1 (if a.preset = .mainnet then 96 else 40) = _; generalize a.preset = pr;cases pr <;> rfl)
    (inRead ha h4 (payloadSpan he (i:=4) (by decide)).fit (payloadSpan he (i:=4) (by decide)).rd)
    (by rw [g1];apply Eq.trans _ (requestedAddr a);generalize a.preset = pr;cases pr <;> rfl) (a.requested) (by rw [b4,orig];exact he.requested)
  have b5 : s5.mem.read8 = s.mem.read8 := by rw [m4]
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := readAt ha h5 (by decide) 5 0 48 (by decide) rfl
    (inRead ha h5 (currentSpan he).fit (currentSpan he).rd)
    (by rw [r4 0 (by decide) (by decide),g0];apply plusAddr (y:=48);omega) (a.current) (by rw [b5,orig];exact he.current)
  have b6 : s6.mem.read8 = s.mem.read8 := by rw [m5];exact b5
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := readAt ha h6 (by decide) 6 2 112 (by decide) rfl
    (inRead ha h6 (forkSpan he).fit (forkSpan he).rd)
    (by rw [r5 2 (by decide) (by decide),r4 2 (by decide) (by decide),g2];apply plusAddr (y:=112);omega) (a.forkEpoch) (by rw [b6,orig];exact he.forkEpoch)
  have b7 : s7.mem.read8 = s.mem.read8 := by rw [m6];exact b6
  have cpu7 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 4) (if a.preset = .mainnet then 5 else 3) 63) s7 = (put s7 7 (addr (epoch a))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 4) (if a.preset = .mainnet then 5 else 3) 63) s7 = (put s7 7 (get s7 4 >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset)).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,r6 4 (by decide) (by decide),r5 4 (by decide) (by decide),x4];exact congrArg (fun w => (put s7 7 w).advancePC) (Lantern.Reference.GetPtc.quotient a.preset (requestedLt he))
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 4) (if a.preset = .mainnet then 5 else 3) 63) rfl rfl rfl 7 (by decide) _ cpu7 [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have b8 : s8.mem.read8 = s.mem.read8 := by rw [m7];exact b7
  have cpu8 : e.prog.evalInst (.bitfield .W64 .UBFM (r 5) (r 5) (if a.preset = .mainnet then 5 else 3) 63) s8 = (put s8 5 (addr (nowEpoch a))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 5) (r 5) (if a.preset = .mainnet then 5 else 3) 63) s8 = (put s8 5 (get s8 5 >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset)).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,r7 5 (by decide) (by decide),r6 5 (by decide) (by decide),x5];exact congrArg (fun w => (put s8 5 w).advancePC) (Lantern.Reference.GetPtc.quotient a.preset (currentLt he))
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op:=.bitfield .W64 .UBFM (r 5) (r 5) (if a.preset = .mainnet then 5 else 3) 63) rfl rfl rfl 5 (by decide) _ cpu8 [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have b9 : s9.mem.read8 = s.mem.read8 := by rw [m8];exact b8
  obtain ⟨s10,h10,p9,flags9,m9,r9⟩ := compareStep ha h9 (by decide) 7 6 rfl
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9];exact b9
  obtain ⟨s11,h11,p10,m10,r10⟩ := branch ha h10 (by decide) (j:=62) .CC 208
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (epoch a < a.forkEpoch)
    (by rw [flags9,subZero,r8 7 (by decide) (by decide),x7,r8 6 (by decide) (by decide),r7 6 (by decide) (by decide),x6,addrVal (epochLt he),addrVal (forkLt he)])
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  exact ⟨_,
    h11,
    ((((((p4.join p5).join p6).join p7).join p8).join p9).join p10),
    b11,
    (by rw [r10 0, r9 0, r8 0 (by decide) (by decide), r7 0 (by decide) (by decide), r6 0 (by decide) (by decide), r5 0 (by decide) (by decide), r4 0 (by decide) (by decide), g0]),
    (by rw [r10 1, r9 1, r8 1 (by decide) (by decide), r7 1 (by decide) (by decide), r6 1 (by decide) (by decide), r5 1 (by decide) (by decide), r4 1 (by decide) (by decide), g1]),
    (by rw [r10 3, r9 3, r8 3 (by decide) (by decide), r7 3 (by decide) (by decide), r6 3 (by decide) (by decide), r5 3 (by decide) (by decide), r4 3 (by decide) (by decide), g3]),
    (by rw [r10 4, r9 4, r8 4 (by decide) (by decide), r7 4 (by decide) (by decide), r6 4 (by decide) (by decide), r5 4 (by decide) (by decide), x4]),
    (by rw [r10 5, r9 5, x8]),
    (by rw [r10 7, r9 7, r8 7 (by decide) (by decide), x7])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
