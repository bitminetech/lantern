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

def incrementLog (e : Env) (a : Args) : List Event := [
    ev e 136 (rd (a.out+8) 8),
    ev e 137,
    ev e 138 (wr (a.out+8) 8),
    ev e 139]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 136 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e 22 t ∧
      Segment e s t (incrementLog e a) ∧
      Published m a t.mem.read8 ws next (k+1) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s136 := s
  have h136 : Ready e 136 s136 := h
  have b136 : s136.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s137,h137,p136,x136,r136,m136⟩ := readAt ha h136 (by decide) 8 4 8 (by decide) rfl
    (readOut ha h136 (outSpan he (off:=8) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 8).symm) (k) (by rw [b136];exact pub.done.2)
  have b137 : s137.mem.read8 = s.mem.read8 := by rw [m136]
  have cpu137 : e.prog.evalInst (immOp .ADD 8 8 0x1) s137 = (put s137 8 (addr (k+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,x136];exact congrArg (fun w => (put s137 8 w).advancePC) (BitVec.ofNat_add k 1).symm
  obtain ⟨s138,h138,p137,x137,r137,m137⟩ := register ha h137 (by decide)
    (op:=immOp .ADD 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu137 [] (Event.mk.injEq .. |>.mpr ⟨h137.pc,h137.sp,rfl,rfl⟩)
  have b138 : s138.mem.read8 = s.mem.read8 := by rw [m137];exact b137
  obtain ⟨s139,h139,p138,wr138,r138⟩ := publish ha h138 (by decide)
    (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr 8 4 8 rfl
    (by rw [r137 4 (by decide) (by decide),r136 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 8).symm) (v:=k+1) inc x137
  rw [b138] at wr138
  have b139 := wr138
  obtain ⟨s140,h140,p139,m139,r139⟩ := back139 ha h139
  have b140 := b139
  rw [← show s140.mem.read8 = s139.mem.read8 by rw [m139]] at b140
  exact ⟨_,
    h140,
    (((p136.join p137).join p138).join p139),
    processed he pub small b140,
    (by rw [r139 0, r138 0, r137 0 (by decide) (by decide), r136 0 (by decide) (by decide), g0]),
    (by rw [r139 2, r138 2, r137 2 (by decide) (by decide), r136 2 (by decide) (by decide), g2]),
    (by rw [r139 4, r138 4, r137 4 (by decide) (by decide), r136 4 (by decide) (by decide), g4]),
    (by rw [r139 11, r138 11, r137 11 (by decide) (by decide), r136 11 (by decide) (by decide), g11]),
    (by rw [r139 9, r138 9, r137 9 (by decide) (by decide), r136 9 (by decide) (by decide), g9]),
    (by rw [r139 10, r138 10, r137 10 (by decide) (by decide), r136 10 (by decide) (by decide), g10]),
    (by rw [r139 12, r138 12, r137 12 (by decide) (by decide), r136 12 (by decide) (by decide), g12]),
    (by rw [r139 13, r138 13, r137 13 (by decide) (by decide), r136 13 (by decide) (by decide), g13]),
    (by rw [r139 5, r138 5, r137 5 (by decide) (by decide), r136 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
