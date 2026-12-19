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

def pnLog (e : Env) (_a : Args) : List Event := [
    ev e 45,
    ev e 46,
    ev e 47]


theorem runPN (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 45 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat))
    (g3 : get s 3 = addr (cursor a j))
    (g6 : get s 6 = addr (n+1)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (pnLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (cursor a (j+1)) ∧
      get t 6 = addr (n) := by
  let s45 := s
  have h45 : Ready e 45 s45 := h
  have b45 : s45.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu45 : e.prog.evalInst (immOp .ADD 3 3 0x30) s45 = (put s45 3 (addr (cursor a (j+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g3];exact congrArg (fun w => (put s45 3 w).advancePC) (newCursor a.prior j)
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=immOp .ADD 3 3 0x30) rfl rfl rfl 3 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45]
  have cpu46 : e.prog.evalInst (immOp .SUB 6 6 0x1) s46 = (put s46 6 (addr (n))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 6 6 1) s46 = (put s46 6 (get s46 6 - 1)).advancePC := by
      change (put s46 6 (AddWithCarry64 (get s46 6) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r45 6 (by decide) (by decide),g6,AddBuilderToRegistry.decOne]
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := register ha h46 (by decide)
    (op:=immOp .SUB 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu46 [] (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  obtain ⟨s48,h48,p47,m47,r47⟩ := back47 ha h47
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  exact ⟨_,
    h48,
    ((p45.join p46).join p47),
    b48,
    (by rw [r47 0, r46 0 (by decide) (by decide), r45 0 (by decide) (by decide), g0]),
    (by rw [r47 2, r46 2 (by decide) (by decide), r45 2 (by decide) (by decide), g2]),
    (by rw [r47 4, r46 4 (by decide) (by decide), r45 4 (by decide) (by decide), g4]),
    (by rw [r47 11, r46 11 (by decide) (by decide), r45 11 (by decide) (by decide), g11]),
    (by rw [r47 9, r46 9 (by decide) (by decide), r45 9 (by decide) (by decide), g9]),
    (by rw [r47 10, r46 10 (by decide) (by decide), r45 10 (by decide) (by decide), g10]),
    (by rw [r47 12, r46 12 (by decide) (by decide), r45 12 (by decide) (by decide), g12]),
    (by rw [r47 13, r46 13 (by decide) (by decide), r45 13 (by decide) (by decide), g13]),
    (by rw [r47 5, r46 5 (by decide) (by decide), r45 5 (by decide) (by decide), g5]),
    (by rw [r47 7, r46 7 (by decide) (by decide), r45 7 (by decide) (by decide), g7]),
    (by rw [r47 1, r46 1 (by decide) (by decide), r45 1 (by decide) (by decide), g1]),
    (by rw [r47 3, r46 3 (by decide) (by decide), x45]),
    (by rw [r47 6, x46])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
