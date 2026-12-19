import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 30 (rd (record a idx+104) 8),
    ev e 31,
    ev e 32]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (hi : idx < a.validators)
    (h : Ready e 30 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if current a < (a.activation idx).toNat then 39 else 33) t ∧
      Segment e s t (activationLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s30 := s
  have h30 : Ready e 30 s30 := h
  have b30 : s30.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 8 1 104 (by decide) rfl
    (inRead ha h30 (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=104);omega) ((a.activation idx).toNat) (by rw [b30,orig];exact he.activation idx hi)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30]
  obtain ⟨s32,h32,p31,flags31,m31,r31⟩ := compareStep ha h31 (by decide) 2 8 rfl
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  obtain ⟨s33,h33,p32,m32,r32⟩ := branch ha h32 (by decide) (j:=39) .CC 28
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (current a < (a.activation idx).toNat)
    (by rw [flags31,subZero,r30 2 (by decide) (by decide),g2,x30,addrVal (currentLt a),addrVal (a.activation idx).toNat_lt])
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  exact ⟨_,
    h33,
    ((p30.join p31).join p32),
    b33,
    (by rw [r32 0, r31 0, r30 0 (by decide) (by decide), g0]),
    (by rw [r32 3, r31 3, r30 3 (by decide) (by decide), g3]),
    (by rw [r32 5, r31 5, r30 5 (by decide) (by decide), g5]),
    (by rw [r32 6, r31 6, r30 6 (by decide) (by decide), g6]),
    (by rw [r32 11, r31 11, r30 11 (by decide) (by decide), g11]),
    (by rw [r32 4, r31 4, r30 4 (by decide) (by decide), g4]),
    (by rw [r32 1, r31 1, r30 1 (by decide) (by decide), g1]),
    (by rw [r32 2, r31 2, r30 2 (by decide) (by decide), g2]),
    (by rw [r32 7, r31 7, r30 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
