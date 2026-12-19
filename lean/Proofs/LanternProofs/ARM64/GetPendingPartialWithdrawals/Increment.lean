import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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
    ev e 156 (rd (a.out+8) 8),
    ev e 157,
    ev e 158 (wr (a.out+8) 8),
    ev e 159]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 156 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a (k+1))) :
    ∃ t, Ready e 26 t ∧
      Segment e s t (incrementLog e a) ∧
      Published m a t.mem.read8 ws next (k+1) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a (k+1)) := by
  let s156 := s
  have h156 : Ready e 156 s156 := h
  have b156 : s156.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s157,h157,p156,x156,r156,m156⟩ := readAt ha h156 (by decide) 8 4 8 (by decide) rfl
    (readOut ha h156 (outSpan he (off:=8) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 8).symm) (k) (by rw [b156];exact pub.done.2)
  have b157 : s157.mem.read8 = s.mem.read8 := by rw [m156]
  have cpu157 : e.prog.evalInst (immOp .ADD 8 8 0x1) s157 = (put s157 8 (addr (k+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x156];exact congrArg (fun w => (put s157 8 w).advancePC) (BitVec.ofNat_add k 1).symm
  obtain ⟨s158,h158,p157,x157,r157,m157⟩ := register ha h157 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu157 [] (Event.mk.injEq .. |>.mpr ⟨h157.pc,h157.sp,rfl,rfl⟩)
  have b158 : s158.mem.read8 = s.mem.read8 := by rw [m157];exact b157
  obtain ⟨s159,h159,p158,wr158,r158⟩ := publish ha h158 (by decide)
    (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr 8 4 8 rfl
    (by rw [r157 4 (by decide) (by decide),r156 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 8).symm) (v:=k+1) inc x157
  rw [b158] at wr158
  have b159 := wr158
  obtain ⟨s160,h160,p159,m159,r159⟩ := back159 ha h159
  have b160 := b159
  rw [← show s160.mem.read8 = s159.mem.read8 by rw [m159]] at b160
  exact ⟨_,
    h160,
    (((p156.join p157).join p158).join p159),
    processed he pub small b160,
    (by rw [r159 0, r158 0, r157 0 (by decide) (by decide), r156 0 (by decide) (by decide), g0]),
    (by rw [r159 2, r158 2, r157 2 (by decide) (by decide), r156 2 (by decide) (by decide), g2]),
    (by rw [r159 4, r158 4, r157 4 (by decide) (by decide), r156 4 (by decide) (by decide), g4]),
    (by rw [r159 11, r158 11, r157 11 (by decide) (by decide), r156 11 (by decide) (by decide), g11]),
    (by rw [r159 9, r158 9, r157 9 (by decide) (by decide), r156 9 (by decide) (by decide), g9]),
    (by rw [r159 10, r158 10, r157 10 (by decide) (by decide), r156 10 (by decide) (by decide), g10]),
    (by rw [r159 12, r158 12, r157 12 (by decide) (by decide), r156 12 (by decide) (by decide), g12]),
    (by rw [r159 13, r158 13, r157 13 (by decide) (by decide), r156 13 (by decide) (by decide), g13]),
    (by rw [r159 5, r158 5, r157 5 (by decide) (by decide), r156 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
