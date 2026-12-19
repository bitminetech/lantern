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

def effectivetestLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 84,
    ev e 85,
    ev e 86,
    ev e 87 (rd (source a idx+80) 8),
    ev e 88,
    ev e 89]


theorem runEffectiveTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e 84 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx)) :
    ∃ t, Ready e (if effective m a idx < 32000000000 then 155 else 90) t ∧
      Segment e s t (effectivetestLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 7 = addr (idx) ∧
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (32000000000) := by
  let s84 := s
  have h84 : Ready e 84 s84 := h
  have b84 : s84.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu84 : e.prog.evalInst (movZ 6 0x4000) s84 = (put s84 6 (addr (16384))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s85,h85,p84,x84,r84,m84⟩ := register ha h84 (by decide)
    (op:=movZ 6 0x4000) rfl rfl rfl 6 (by decide) _ cpu84 [] (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have b85 : s85.mem.read8 = s.mem.read8 := by rw [m84]
  have cpu85 : e.prog.evalInst (.moveWide .W64 .MOVK (r 6) 29529 16) s85 = (put s85 6 (addr (0x73594000))).advancePC := by
    change (put s85 6 ((get s85 6 &&& ~~~((0xffff#64) <<< 16)) |||
      ((29529 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x84];rfl
  obtain ⟨s86,h86,p85,x85,r85,m85⟩ := register ha h85 (by decide)
    (op:=.moveWide .W64 .MOVK (r 6) 29529 16) rfl rfl rfl 6 (by decide) _ cpu85 [] (Event.mk.injEq .. |>.mpr ⟨h85.pc,h85.sp,rfl,rfl⟩)
  have b86 : s86.mem.read8 = s.mem.read8 := by rw [m85];exact b85
  have cpu86 : e.prog.evalInst (.moveWide .W64 .MOVK (r 6) 7 32) s86 = (put s86 6 (addr (32000000000))).advancePC := by
    change (put s86 6 ((get s86 6 &&& ~~~((0xffff#64) <<< 32)) |||
      ((7 : BitVec 16).zeroExtend 64 <<< 32))).advancePC = _
    rw [x85];rfl
  obtain ⟨s87,h87,p86,x86,r86,m86⟩ := register ha h86 (by decide)
    (op:=.moveWide .W64 .MOVK (r 6) 7 32) rfl rfl rfl 6 (by decide) _ cpu86 [] (Event.mk.injEq .. |>.mpr ⟨h86.pc,h86.sp,rfl,rfl⟩)
  have b87 : s87.mem.read8 = s.mem.read8 := by rw [m86];exact b86
  obtain ⟨s88,h88,p87,x87,r87,m87⟩ := readAt ha h87 (by decide) 8 3 80 (by decide) rfl
    (inRead ha h87 (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).rd)
    (by rw [r86 3 (by decide) (by decide),r85 3 (by decide) (by decide),r84 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 80).symm) (effective m a idx) (by rw [b87];exact (read.read he (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans rfl)
  have b88 : s88.mem.read8 = s.mem.read8 := by rw [m87];exact b87
  obtain ⟨s89,h89,p88,flags88,m88,r88⟩ := compareStep ha h88 (by decide) 8 6 rfl
  have b89 : s89.mem.read8 = s.mem.read8 := by rw [m88];exact b88
  obtain ⟨s90,h90,p89,m89,r89⟩ := branch ha h89 (by decide) (j:=155) .CC 264
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (effective m a idx < 32000000000)
    (by rw [flags88,subZero,x87,addrVal (show effective m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r87 6 (by decide) (by decide),x86,addrVal (by decide : 32000000000 < 2^64)])
  have b90 : s90.mem.read8 = s.mem.read8 := by rw [m89];exact b89
  exact ⟨_,
    h90,
    (((((p84.join p85).join p86).join p87).join p88).join p89),
    b90,
    (by rw [r89 0, r88 0, r87 0 (by decide) (by decide), r86 0 (by decide) (by decide), r85 0 (by decide) (by decide), r84 0 (by decide) (by decide), g0]),
    (by rw [r89 2, r88 2, r87 2 (by decide) (by decide), r86 2 (by decide) (by decide), r85 2 (by decide) (by decide), r84 2 (by decide) (by decide), g2]),
    (by rw [r89 4, r88 4, r87 4 (by decide) (by decide), r86 4 (by decide) (by decide), r85 4 (by decide) (by decide), r84 4 (by decide) (by decide), g4]),
    (by rw [r89 11, r88 11, r87 11 (by decide) (by decide), r86 11 (by decide) (by decide), r85 11 (by decide) (by decide), r84 11 (by decide) (by decide), g11]),
    (by rw [r89 9, r88 9, r87 9 (by decide) (by decide), r86 9 (by decide) (by decide), r85 9 (by decide) (by decide), r84 9 (by decide) (by decide), g9]),
    (by rw [r89 10, r88 10, r87 10 (by decide) (by decide), r86 10 (by decide) (by decide), r85 10 (by decide) (by decide), r84 10 (by decide) (by decide), g10]),
    (by rw [r89 12, r88 12, r87 12 (by decide) (by decide), r86 12 (by decide) (by decide), r85 12 (by decide) (by decide), r84 12 (by decide) (by decide), g12]),
    (by rw [r89 13, r88 13, r87 13 (by decide) (by decide), r86 13 (by decide) (by decide), r85 13 (by decide) (by decide), r84 13 (by decide) (by decide), g13]),
    (by rw [r89 5, r88 5, r87 5 (by decide) (by decide), r86 5 (by decide) (by decide), r85 5 (by decide) (by decide), r84 5 (by decide) (by decide), g5]),
    (by rw [r89 7, r88 7, r87 7 (by decide) (by decide), r86 7 (by decide) (by decide), r85 7 (by decide) (by decide), r84 7 (by decide) (by decide), g7]),
    (by rw [r89 1, r88 1, r87 1 (by decide) (by decide), r86 1 (by decide) (by decide), r85 1 (by decide) (by decide), r84 1 (by decide) (by decide), g1]),
    (by rw [r89 3, r88 3, r87 3 (by decide) (by decide), r86 3 (by decide) (by decide), r85 3 (by decide) (by decide), r84 3 (by decide) (by decide), g3]),
    (by rw [r89 6, r88 6, r87 6 (by decide) (by decide), x86])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
