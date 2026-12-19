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

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 68 (rd (field a+16) 8),
    ev e 69,
    ev e 70,
    ev e 71,
    ev e 72 (rd (account a idx) 8),
    ev e 73,
    ev e 74]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e 68 s)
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
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e (if balance m a idx < sum.toNat then 168 else 75) t ∧
      Segment e s t (balanceLog e a idx) ∧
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
      get t 1 = addr (sum.toNat) ∧
      get t 8 = addr (balance m a idx) := by
  let s68 := s
  have h68 : Ready e 68 s68 := h
  have b68 : s68.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s69,h69,p68,x68,r68,m68⟩ := readAt ha h68 (by decide) 3 9 16 (by decide) rfl
    (inRead ha h68 (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).rd)
    (by rw [g9];exact (BitVec.ofNat_add (field a) 16).symm) (a.funds) (by rw [b68];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.funds)
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68]
  have cpu69 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) s69 = (put s69 3 (addr (pool a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 0) (r 3)) s69 = _
    rw [addRegStep,r68 0 (by decide) (by decide),g0,x68]
    exact congrArg (fun w => (put s69 3 w).advancePC) ((BitVec.ofNat_add (a.state) (a.funds)).symm)
  obtain ⟨s70,h70,p69,x69,r69,m69⟩ := register ha h69 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 0) (r 3) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu69 [] (Event.mk.injEq .. |>.mpr ⟨h69.pc,h69.sp,rfl,rfl⟩)
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69];exact b69
  have cpu70 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 7) 61 60) s70 = (put s70 8 (addr (idx*8))).advancePC := by
    change (put s70 8 (get s70 7 <<< (3:Nat))).advancePC = _
    rw [r69 7 (by decide) (by decide),r68 7 (by decide) (by decide),g7,leftShift]
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := register ha h70 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 7) 61 60) rfl rfl rfl 8 (by decide) _ cpu70 [] (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70];exact b70
  have cpu71 : e.prog.evalInst (.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) s71 = (put s71 3 (addr (account a idx))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 3) (r 3) (r 8)) s71 = _
    rw [addRegStep,r70 3 (by decide) (by decide),x69,x70]
    exact congrArg (fun w => (put s71 3 w).advancePC) ((BitVec.ofNat_add (pool a) (idx*8)).symm)
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := register ha h71 (by decide)
    (op:=.addSubShift .W64 .ADD (r 3) (r 3) (r 8) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu71 [] (Event.mk.injEq .. |>.mpr ⟨h71.pc,h71.sp,rfl,rfl⟩)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  obtain ⟨s73,h73,p72,x72,r72,m72⟩ := readAt ha h72 (by decide) 8 3 0 (by decide) rfl
    (inRead ha h72 (accountSpan he hi).fit (accountSpan he hi).rd)
    (by rw [x71];exact BitVec.add_zero _) (balance m a idx) (by rw [b72];exact (read.read he (accountSpan he hi).toInput).trans rfl)
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  obtain ⟨s74,h74,p73,flags73,m73,r73⟩ := compareStep ha h73 (by decide) 8 1 rfl
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  obtain ⟨s75,h75,p74,m74,r74⟩ := branch ha h74 (by decide) (j:=168) .CC 376
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (balance m a idx < sum.toNat)
    (by rw [flags73,subZero,x72,addrVal (show balance m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r72 1 (by decide) (by decide),r71 1 (by decide) (by decide),r70 1 (by decide) (by decide),r69 1 (by decide) (by decide),r68 1 (by decide) (by decide),g1,addrVal (UInt64.toNat_lt _)])
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74];exact b74
  exact ⟨_,
    h75,
    ((((((p68.join p69).join p70).join p71).join p72).join p73).join p74),
    b75,
    (by rw [r74 0, r73 0, r72 0 (by decide) (by decide), r71 0 (by decide) (by decide), r70 0 (by decide) (by decide), r69 0 (by decide) (by decide), r68 0 (by decide) (by decide), g0]),
    (by rw [r74 2, r73 2, r72 2 (by decide) (by decide), r71 2 (by decide) (by decide), r70 2 (by decide) (by decide), r69 2 (by decide) (by decide), r68 2 (by decide) (by decide), g2]),
    (by rw [r74 4, r73 4, r72 4 (by decide) (by decide), r71 4 (by decide) (by decide), r70 4 (by decide) (by decide), r69 4 (by decide) (by decide), r68 4 (by decide) (by decide), g4]),
    (by rw [r74 11, r73 11, r72 11 (by decide) (by decide), r71 11 (by decide) (by decide), r70 11 (by decide) (by decide), r69 11 (by decide) (by decide), r68 11 (by decide) (by decide), g11]),
    (by rw [r74 9, r73 9, r72 9 (by decide) (by decide), r71 9 (by decide) (by decide), r70 9 (by decide) (by decide), r69 9 (by decide) (by decide), r68 9 (by decide) (by decide), g9]),
    (by rw [r74 10, r73 10, r72 10 (by decide) (by decide), r71 10 (by decide) (by decide), r70 10 (by decide) (by decide), r69 10 (by decide) (by decide), r68 10 (by decide) (by decide), g10]),
    (by rw [r74 12, r73 12, r72 12 (by decide) (by decide), r71 12 (by decide) (by decide), r70 12 (by decide) (by decide), r69 12 (by decide) (by decide), r68 12 (by decide) (by decide), g12]),
    (by rw [r74 13, r73 13, r72 13 (by decide) (by decide), r71 13 (by decide) (by decide), r70 13 (by decide) (by decide), r69 13 (by decide) (by decide), r68 13 (by decide) (by decide), g13]),
    (by rw [r74 5, r73 5, r72 5 (by decide) (by decide), r71 5 (by decide) (by decide), r70 5 (by decide) (by decide), r69 5 (by decide) (by decide), r68 5 (by decide) (by decide), g5]),
    (by rw [r74 7, r73 7, r72 7 (by decide) (by decide), r71 7 (by decide) (by decide), r70 7 (by decide) (by decide), r69 7 (by decide) (by decide), r68 7 (by decide) (by decide), g7]),
    (by rw [r74 1, r73 1, r72 1 (by decide) (by decide), r71 1 (by decide) (by decide), r70 1 (by decide) (by decide), r69 1 (by decide) (by decide), r68 1 (by decide) (by decide), g1]),
    (by rw [r74 8, r73 8, x72])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
