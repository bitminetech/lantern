import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def bumpLog (e : Env) (a : Args) : List Event := [
    ev e 129 (rd (a.out+32) 8),
    ev e 130,
    ev e 131 (wr (a.out+32) 8)]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem.read8 (a.out+32) = pos)
    (h : Ready e 129 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e 132 t ∧
      Segment e s t (bumpLog e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (a.out+32) 8 (pos+1) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s129 := s
  have h129 : Ready e 129 s129 := h
  have b129 : s129.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s130,h130,p129,x129,r129,m129⟩ := readAt ha h129 (by decide) 8 4 32 (by decide) rfl
    (readOut ha h129 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (pos) (by rw [b129];exact count)
  have b130 : s130.mem.read8 = s.mem.read8 := by rw [m129]
  have cpu130 : e.prog.evalInst (immOp .ADD 8 8 0x1) s130 = (put s130 8 (addr (pos+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x129];exact congrArg (fun w => (put s130 8 w).advancePC) (BitVec.ofNat_add pos 1).symm
  obtain ⟨s131,h131,p130,x130,r130,m130⟩ := register ha h130 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu130 [] (Event.mk.injEq .. |>.mpr ⟨h130.pc,h130.sp,rfl,rfl⟩)
  have b131 : s131.mem.read8 = s.mem.read8 := by rw [m130];exact b130
  obtain ⟨s132,h132,p131,wr131,r131⟩ := publish ha h131 (by decide)
    (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr 8 4 32 rfl
    (by rw [r130 4 (by decide) (by decide),r129 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 32).symm) (v:=pos+1) (by have := params a;omega) x130
  rw [b131] at wr131
  have b132 := wr131
  exact ⟨_,
    h132,
    ((p129.join p130).join p131),
    b132,
    (by rw [r131 0, r130 0 (by decide) (by decide), r129 0 (by decide) (by decide), g0]),
    (by rw [r131 2, r130 2 (by decide) (by decide), r129 2 (by decide) (by decide), g2]),
    (by rw [r131 4, r130 4 (by decide) (by decide), r129 4 (by decide) (by decide), g4]),
    (by rw [r131 11, r130 11 (by decide) (by decide), r129 11 (by decide) (by decide), g11]),
    (by rw [r131 9, r130 9 (by decide) (by decide), r129 9 (by decide) (by decide), g9]),
    (by rw [r131 10, r130 10 (by decide) (by decide), r129 10 (by decide) (by decide), g10]),
    (by rw [r131 12, r130 12 (by decide) (by decide), r129 12 (by decide) (by decide), g12]),
    (by rw [r131 13, r130 13 (by decide) (by decide), r129 13 (by decide) (by decide), g13]),
    (by rw [r131 5, r130 5 (by decide) (by decide), r129 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
