import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def beginpayLog (e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : List Event := [
    ev e 60,
    ev e 61,
    ev e 62,
    ev e 63]


theorem runBeginPay (ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginPay idx acc))
    (_orig : s.mem.read8 = m)
    (h : Ready e 60 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e 64 t ∧
      Segment e s t (beginpayLog e a idx acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (payBase a+56*0) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (length a-0) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc) := by
  let s60 := s
  have h60 : Ready e 60 s60 := h
  have b60 : s60.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  have cpu60 : e.prog.evalInst (movZ 1 (if a.preset = .mainnet then 51472 else 10648)) s60 = (put s60 1 (addr ((GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s61,h61,p60,x60,r60,m60⟩ := register ha h60 (by decide)
    (op:=movZ 1 (if a.preset = .mainnet then 51472 else 10648)) rfl rfl rfl 1 (by decide) _ cpu60 [] (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60]
  have cpu61 : e.prog.evalInst (.moveWide .W64 .MOVK (r 1) (if a.preset = .mainnet then 41 else 0) 16) s61 = (put s61 1 (addr (GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset))).advancePC := by
    change (put s61 1 ((get s61 1 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x60];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := register ha h61 (by decide)
    (op:=.moveWide .W64 .MOVK (r 1) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 1 (by decide) _ cpu61 [] (Event.mk.injEq .. |>.mpr ⟨h61.pc,h61.sp,rfl,rfl⟩)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61];exact b61
  have cpu62 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s62 = (put s62 1 (addr (a.state+GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s62 = _
    rw [addRegStep,r61 0 (by decide) (by decide),r60 0 (by decide) (by decide),g0,x61]
    exact congrArg (fun w => (put s62 1 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  have cpu63 : e.prog.evalInst (movZ 3 (if a.preset = .mainnet then 64 else 16)) s63 = (put s63 3 (addr (length a))).advancePC := by
    rw [movZStep];unfold length cfg;generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s64,h64,p63,x63,r63,m63⟩ := register ha h63 (by decide)
    (op:=movZ 3 (if a.preset = .mainnet then 64 else 16)) rfl rfl rfl 3 (by decide) _ cpu63 [] (Event.mk.injEq .. |>.mpr ⟨h63.pc,h63.sp,rfl,rfl⟩)
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63];exact b63
  exact ⟨_,
    h64,
    (((p60.join p61).join p62).join p63),
    b64,
    (by rw [r63 0 (by decide) (by decide), r62 0 (by decide) (by decide), r61 0 (by decide) (by decide), r60 0 (by decide) (by decide), g0]),
    (by rw [r63 1 (by decide) (by decide),x62];rfl),
    (by rw [r63 2 (by decide) (by decide), r62 2 (by decide) (by decide), r61 2 (by decide) (by decide), r60 2 (by decide) (by decide), g2]),
    x63,
    (by rw [r63 4 (by decide) (by decide), r62 4 (by decide) (by decide), r61 4 (by decide) (by decide), r60 4 (by decide) (by decide), g4]),
    (by rw [r63 5 (by decide) (by decide), r62 5 (by decide) (by decide), r61 5 (by decide) (by decide), r60 5 (by decide) (by decide), g5]),
    (by rw [r63 6 (by decide) (by decide), r62 6 (by decide) (by decide), r61 6 (by decide) (by decide), r60 6 (by decide) (by decide), g6]),
    (by rw [r63 7 (by decide) (by decide), r62 7 (by decide) (by decide), r61 7 (by decide) (by decide), r60 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
