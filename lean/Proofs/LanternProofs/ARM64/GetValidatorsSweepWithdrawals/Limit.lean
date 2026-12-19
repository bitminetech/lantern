import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def limitLog (e : Env) (a : Args) : List Event := [
    ev e 3 (rd (a.prior+16) 8),
    ev e 4,
    ev e 5]


theorem runLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 3 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (if limit a-1 < a.used then 169 else 6) t ∧
      Segment e s t (limitLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.number) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) := by
  let s3 := s
  have h3 : Ready e 3 s3 := h
  have b3 : s3.mem.read8 = m := orig
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 11 2 16 (by decide) rfl
    (inRead ha h3 (priorSpan he (off:=16) (by decide) (by omega)).fit (priorSpan he (off:=16) (by decide) (by omega)).rd)
    (by rw [g2];exact (BitVec.ofNat_add (a.prior) 16).symm) (a.used) (by rw [b3];exact he.priorSize)
  have b4 : s4.mem.read8 = m := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,flags4,m4,r4⟩ := cmpConstant ha h4 (by decide) 11 (if a.mode.preset = .mainnet then 15 else 3) rfl
  have b5 : s5.mem.read8 = m := by rw [m4];exact b4
  obtain ⟨s6,h6,p5,m5,r5⟩ := branch ha h5 (by decide) (j:=169) .HI 656
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (limit a-1 < a.used)
    (by
      rw [flags4,above,x3,addrVal he.usedLt]
      unfold limit  maxCount
      unfold Args.mode;cases a.preset <;> cases a.era <;> rfl)
  have b6 : s6.mem.read8 = m := by rw [m5];exact b5
  exact ⟨_,
    h6,
    ((p3.join p4).join p5),
    b6,
    (by rw [r5 0, r4 0, r3 0 (by decide) (by decide), g0]),
    (by rw [r5 1, r4 1, r3 1 (by decide) (by decide), g1]),
    (by rw [r5 2, r4 2, r3 2 (by decide) (by decide), g2]),
    (by rw [r5 4, r4 4, r3 4 (by decide) (by decide), g4]),
    (by rw [r5 11, r4 11, x3])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
