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

def scratchLog (e : Env) (a : Args) : List Event := [
    ev e 0 (rd (a.scratch) 8),
    ev e 1,
    ev e 2]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (a.prior))
    (g3 : get s 3 = addr (a.scratch))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (if a.capacity < need a then 167 else 3) t ∧
      Segment e s t (scratchLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.number) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = m := orig
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 8 3 0 (by decide) rfl
    (inRead ha h0 (scratchSpan he).fit (scratchSpan he).rd)
    (by rw [g3];exact BitVec.add_zero _) (a.capacity) (by rw [b0];exact he.size)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  obtain ⟨s2,h2,p1,flags1,m1,r1⟩ := cmpConstant ha h1 (by decide) 8 (if a.mode.preset = .mainnet then 800 else 224) rfl
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  obtain ⟨s3,h3,p2,m2,r2⟩ := branch ha h2 (by decide) (j:=167) .CC 660
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.capacity < need a)
    (by
      rw [flags1,subZero,x0,addrVal he.capLt]
      unfold need listBytes maxCount
      unfold Args.mode;cases a.preset <;> cases a.era <;> rfl)
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  exact ⟨_,
    h3,
    ((p0.join p1).join p2),
    b3,
    (by rw [r2 0, r1 0, r0 0 (by decide) (by decide), g0]),
    (by rw [r2 1, r1 1, r0 1 (by decide) (by decide), g1]),
    (by rw [r2 2, r1 2, r0 2 (by decide) (by decide), g2]),
    (by rw [r2 4, r1 4, r0 4 (by decide) (by decide), g4])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
