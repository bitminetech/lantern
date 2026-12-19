import LanternProofs.ValidatorSweepMatching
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
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def incrementLog (e : Env) (a : Args) : List Event := [
    ev e 161 (rd (a.out+8) 8),
    ev e 162,
    ev e 163 (wr (a.out+8) 8),
    ev e 164]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 161 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e 25 t ∧
      Segment e s t (incrementLog e a) ∧
      Published m a t.mem.read8 ws next (k+1) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s161 := s
  have h161 : Ready e 161 s161 := h
  have b161 : s161.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s162,h162,p161,x161,r161,m161⟩ := readAt ha h161 (by decide) 8 4 8 (by decide) rfl
    (readOut ha h161 (outSpan he (off:=8) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 8).symm) (k) (by rw [b161];exact pub.done.2)
  have b162 : s162.mem.read8 = s.mem.read8 := by rw [m161]
  have cpu162 : e.prog.evalInst (immOp .ADD 8 8 0x1) s162 = (put s162 8 (addr (k+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x161];exact congrArg (fun w => (put s162 8 w).advancePC) (BitVec.ofNat_add k 1).symm
  obtain ⟨s163,h163,p162,x162,r162,m162⟩ := register ha h162 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu162 [] (Event.mk.injEq .. |>.mpr ⟨h162.pc,h162.sp,rfl,rfl⟩)
  have b163 : s163.mem.read8 = s.mem.read8 := by rw [m162];exact b162
  obtain ⟨s164,h164,p163,wr163,r163⟩ := publish ha h163 (by decide)
    (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr 8 4 8 rfl
    (by rw [r162 4 (by decide) (by decide),r161 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 8).symm) (v:=k+1) inc x162
  rw [b163] at wr163
  have b164 := wr163
  obtain ⟨s165,h165,p164,m164,r164⟩ := back164 ha h164
  have b165 := b164
  rw [← show s165.mem.read8 = s164.mem.read8 by rw [m164]] at b165
  exact ⟨_,
    h165,
    (((p161.join p162).join p163).join p164),
    processed he pub small b165,
    (by rw [r164 0, r163 0, r162 0 (by decide) (by decide), r161 0 (by decide) (by decide), g0]),
    (by rw [r164 2, r163 2, r162 2 (by decide) (by decide), r161 2 (by decide) (by decide), g2]),
    (by rw [r164 4, r163 4, r162 4 (by decide) (by decide), r161 4 (by decide) (by decide), g4]),
    (by rw [r164 11, r163 11, r162 11 (by decide) (by decide), r161 11 (by decide) (by decide), g11]),
    (by rw [r164 9, r163 9, r162 9 (by decide) (by decide), r161 9 (by decide) (by decide), g9]),
    (by rw [r164 10, r163 10, r162 10 (by decide) (by decide), r161 10 (by decide) (by decide), g10]),
    (by rw [r164 12, r163 12, r162 12 (by decide) (by decide), r161 12 (by decide) (by decide), g12]),
    (by rw [r164 13, r163 13, r162 13 (by decide) (by decide), r161 13 (by decide) (by decide), g13]),
    (by rw [r164 5, r163 5, r162 5 (by decide) (by decide), r161 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
