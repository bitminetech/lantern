import LanternProofs.ValidatorSweepAmounts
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

def capLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 86,
    ev e 87,
    ev e 88,
    ev e 89 (rd (source a idx+48) 1),
    ev e 90,
    ev e 91]


theorem runCap (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e 86 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx)) :
    ∃ t, Ready e (if prefixByte m a idx = 1 then 93 else 92) t ∧
      Segment e s t (capLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (32000000000) := by
  let s86 := s
  have h86 : Ready e 86 s86 := h
  have b86 : s86.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu86 : e.prog.evalInst (movZ 6 0x4000) s86 = (put s86 6 (addr (16384))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s87,h87,p86,x86,r86,m86⟩ := register ha h86 (by decide)
    (op:=movZ 6 0x4000) rfl rfl rfl 6 (by decide) _ cpu86 [] (Event.mk.injEq .. |>.mpr ⟨h86.pc,h86.sp,rfl,rfl⟩)
  have b87 : s87.mem.read8 = s.mem.read8 := by rw [m86]
  have cpu87 : e.prog.evalInst (.moveWide .W64 .MOVK (r 6) 29529 16) s87 = (put s87 6 (addr (0x73594000))).advancePC := by
    change (put s87 6 ((get s87 6 &&& ~~~((0xffff#64) <<< 16)) |||
      ((29529 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x86];rfl
  obtain ⟨s88,h88,p87,x87,r87,m87⟩ := register ha h87 (by decide)
    (op:=.moveWide .W64 .MOVK (r 6) 29529 16) rfl rfl rfl 6 (by decide) _ cpu87 [] (Event.mk.injEq .. |>.mpr ⟨h87.pc,h87.sp,rfl,rfl⟩)
  have b88 : s88.mem.read8 = s.mem.read8 := by rw [m87];exact b87
  have cpu88 : e.prog.evalInst (.moveWide .W64 .MOVK (r 6) 7 32) s88 = (put s88 6 (addr (32000000000))).advancePC := by
    change (put s88 6 ((get s88 6 &&& ~~~((0xffff#64) <<< 32)) |||
      ((7 : BitVec 16).zeroExtend 64 <<< 32))).advancePC = _
    rw [x87];rfl
  obtain ⟨s89,h89,p88,x88,r88,m88⟩ := register ha h88 (by decide)
    (op:=.moveWide .W64 .MOVK (r 6) 7 32) rfl rfl rfl 6 (by decide) _ cpu88 [] (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have b89 : s89.mem.read8 = s.mem.read8 := by rw [m88];exact b88
  obtain ⟨s90,h90,p89,x89,r89,m89⟩ := readOne ha h89 (by decide) 8 3 48 (by decide) rfl
    (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (itemSpan he hi (off:=48) (n:=1) (by decide)).rd
    (by rw [r88 3 (by decide) (by decide),r87 3 (by decide) (by decide),r86 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 48).symm) (prefixByte m a idx) (by rw [b89];exact (read.read he (itemSpan he hi (off:=48) (n:=1) (by decide))).trans (prefixRead _ _ _))
  have b90 : s90.mem.read8 = s.mem.read8 := by rw [m89];exact b89
  obtain ⟨s91,h91,p90,flags90,m90,r90⟩ := cmpConstant ha h90 (by decide) 8 0x1 rfl
  have b91 : s91.mem.read8 = s.mem.read8 := by rw [m90];exact b90
  obtain ⟨s92,h92,p91,m91,r91⟩ := branch ha h91 (by decide) (j:=93) .EQ 8
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (prefixByte m a idx = 1)
    (by rw [flags90];simp only [ConditionHolds,subZ];rw [x89];exact wordEq (prefixLt _ _ _) (by decide : 1 < 2^64))
  have b92 : s92.mem.read8 = s.mem.read8 := by rw [m91];exact b91
  exact ⟨_,
    h92,
    (((((p86.join p87).join p88).join p89).join p90).join p91),
    b92,
    (by rw [r91 0, r90 0, r89 0 (by decide) (by decide), r88 0 (by decide) (by decide), r87 0 (by decide) (by decide), r86 0 (by decide) (by decide), g0]),
    (by rw [r91 2, r90 2, r89 2 (by decide) (by decide), r88 2 (by decide) (by decide), r87 2 (by decide) (by decide), r86 2 (by decide) (by decide), g2]),
    (by rw [r91 4, r90 4, r89 4 (by decide) (by decide), r88 4 (by decide) (by decide), r87 4 (by decide) (by decide), r86 4 (by decide) (by decide), g4]),
    (by rw [r91 11, r90 11, r89 11 (by decide) (by decide), r88 11 (by decide) (by decide), r87 11 (by decide) (by decide), r86 11 (by decide) (by decide), g11]),
    (by rw [r91 9, r90 9, r89 9 (by decide) (by decide), r88 9 (by decide) (by decide), r87 9 (by decide) (by decide), r86 9 (by decide) (by decide), g9]),
    (by rw [r91 10, r90 10, r89 10 (by decide) (by decide), r88 10 (by decide) (by decide), r87 10 (by decide) (by decide), r86 10 (by decide) (by decide), g10]),
    (by rw [r91 12, r90 12, r89 12 (by decide) (by decide), r88 12 (by decide) (by decide), r87 12 (by decide) (by decide), r86 12 (by decide) (by decide), g12]),
    (by rw [r91 13, r90 13, r89 13 (by decide) (by decide), r88 13 (by decide) (by decide), r87 13 (by decide) (by decide), r86 13 (by decide) (by decide), g13]),
    (by rw [r91 5, r90 5, r89 5 (by decide) (by decide), r88 5 (by decide) (by decide), r87 5 (by decide) (by decide), r86 5 (by decide) (by decide), g5]),
    (by rw [r91 7, r90 7, r89 7 (by decide) (by decide), r88 7 (by decide) (by decide), r87 7 (by decide) (by decide), r86 7 (by decide) (by decide), g7]),
    (by rw [r91 1, r90 1, r89 1 (by decide) (by decide), r88 1 (by decide) (by decide), r87 1 (by decide) (by decide), r86 1 (by decide) (by decide), g1]),
    (by rw [r91 3, r90 3, r89 3 (by decide) (by decide), r88 3 (by decide) (by decide), r87 3 (by decide) (by decide), r86 3 (by decide) (by decide), g3]),
    (by rw [r91 6, r90 6, r89 6 (by decide) (by decide), x88])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
