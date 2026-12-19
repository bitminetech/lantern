import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def rateLog (e : Env) (a : Args) : List Event := [
    ev e 28 (rd (a.config+200) 8)]


theorem runRate (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 0)
    (h : Ready e 28 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config+192))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (current a))
    (_g2 : get s 2 = addr (0))
    (g11 : get s 11 = addr (flagsField a)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (rateLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.config+192) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (current a) ∧
      get t 2 = addr (a.rate.toNat) ∧
      get t 11 = addr (flagsField a) := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : s28.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := readAt ha h28 (by decide) 2 1 8 (by decide) rfl
    (inRead ha h28 (configSpan he (off:=200) (by decide)).fit (configSpan he (off:=200) (by decide)).rd)
    (by rw [g1];exact (BitVec.ofNat_add (a.config+192) 8).symm) (a.rate.toNat) (by rw [b28];exact (read.read (Nat.zero_le _) (configSpan he (off:=200) (by decide)).toInput).trans he.rate)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28]
  exact ⟨_,
    h29,
    p28,
    b29,
    (by rw [r28 0 (by decide) (by decide), g0]),
    (by rw [r28 1 (by decide) (by decide), g1]),
    (by rw [r28 3 (by decide) (by decide), g3]),
    (by rw [r28 7 (by decide) (by decide), g7]),
    (by rw [r28 10 (by decide) (by decide), g10]),
    (by rw [r28 4 (by decide) (by decide), g4]),
    x28,
    (by rw [r28 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
