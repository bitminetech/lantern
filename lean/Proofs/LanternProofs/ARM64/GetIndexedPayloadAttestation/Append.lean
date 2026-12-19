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
def appendLog (e : Env) (a : Args) (j : Nat) (k : Nat) : List Event := [
    ev e 30 (rd (seat a (pos a j k)) 8),
    ev e 31 (wr (cell a (selected a (pos a j k)).length) 8),
    ev e 32]


theorem runAppend (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read8)
    (en : sufficient a)
    (hit : available a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (yes : chosen a (pos a j k) = true)
    (h : Ready e 30 s)
    (g0 : get s 0 = addr (seat a (pos a j k)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a j k)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j))
    (g4 : get s 4 = addr (mask a j k))
    (g5 : get s 5 = addr (bits a.preset - k)) :
    ∃ t, Ready e 33 t ∧
      Segment e s t (appendLog e a j k) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) ∧
      get t 0 = addr (seat a (pos a j k)) ∧
      get t 1 = addr (maskAddr a j) ∧
      get t 2 = addr (cell a ((selected a (pos a j k)).length+1)) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset - j) ∧
      get t 4 = addr (mask a j k) ∧
      get t 5 = addr (bits a.preset - k) := by
  let s30 := s
  have h30 : Ready e 30 s30 := h
  have b30 : s30.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 7 0 0 (by decide) rfl
    (inRead ha h30 (seatSpan he hit (posLt hj hk)).fit (seatSpan he hit (posLt hj hk)).rd)
    (by rw [g0];exact BitVec.add_zero _) ((a.members (pos a j k)).toNat) (by rw [b30];exact read.readSeat he hit (posLt hj hk))
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30]
  obtain ⟨s32,h32,p31,wr31,r31⟩ := publish ha h31 (by decide)
    (cellSpan he en hit (posLt hj hk) yes).fit (cellSpan he en hit (posLt hj hk) yes).wr 7 2 0 rfl
    (by rw [r30 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (v:=(a.members (pos a j k)).toNat) (a.members (pos a j k)).toNat_lt (by rw [ite_eq_right (by decide)];exact x30)
  rw [b31] at wr31
  have b32 := wr31
  have cpu32 : e.prog.evalInst (immOp .ADD 2 2 0x8) s32 = (put s32 2 (addr (cell a ((selected a (pos a j k)).length+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r31 2,r30 2 (by decide) (by decide),g2];exact congrArg (fun w => (put s32 2 w).advancePC) (plusAddr _ 8 _ (by unfold cell;omega))
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=immOp .ADD 2 2 0x8) rfl rfl rfl 2 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : Wrote s.mem.read8 s33.mem.read8 (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) := by rw [m32];exact b32
  exact ⟨_,
    h33,
    ((p30.join p31).join p32),
    b33,
    (by rw [r32 0 (by decide) (by decide), r31 0, r30 0 (by decide) (by decide), g0]),
    (by rw [r32 1 (by decide) (by decide), r31 1, r30 1 (by decide) (by decide), g1]),
    x32,
    (by rw [r32 3 (by decide) (by decide), r31 3, r30 3 (by decide) (by decide), g3]),
    (by rw [r32 6 (by decide) (by decide), r31 6, r30 6 (by decide) (by decide), g6]),
    (by rw [r32 4 (by decide) (by decide), r31 4, r30 4 (by decide) (by decide), g4]),
    (by rw [r32 5 (by decide) (by decide), r31 5, r30 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
