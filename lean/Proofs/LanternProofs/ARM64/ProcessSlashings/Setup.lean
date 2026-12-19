import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.ARM64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}
def setupLog (e : Env) (_a : Args) : List Event := [
    ev e 32,
    ev e 33,
    ev e 34,
    ev e 35,
    ev e 36]


theorem runSetup (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 32 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (setupLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 4 = addr (window a.preset-0) ∧
      get t 1 = addr (slash a 0) ∧
      get t 8 = addr (0) := by
  let s32 := s
  have h32 : Ready e 32 s32 := h
  have b32 : s32.mem.read8 = s.mem.read8 := rfl
  have cpu32 : e.prog.evalInst (movZ 1 (match a.mode with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 6472 | .smallBellatrix => 6472 | .smallElectra => 6472)) s32 = (put s32 1 (addr ((slashOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=movZ 1 (match a.mode with | .phase0 => 328 | .altair => 328 | .bellatrix => 328 | .electra => 328 | .smallAltair => 6472 | .smallBellatrix => 6472 | .smallElectra => 6472)) rfl rfl rfl 1 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32]
  have cpu33 : e.prog.evalInst (.moveWide .W64 .MOVK (r 1) (match a.mode with | .phase0 => 40 | .altair => 40 | .bellatrix => 40 | .electra => 40 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) 16) s33 = (put s33 1 (addr (slashOffset a.preset))).advancePC := by
    change (put s33 1 ((get s33 1 &&& ~~~((0xffff#64) <<< 16)) |||
      (((match a.mode with | .phase0 => 40 | .altair => 40 | .bellatrix => 40 | .electra => 40 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x32];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op:=.moveWide .W64 .MOVK (r 1) (match a.mode with | .phase0 => 40 | .altair => 40 | .bellatrix => 40 | .electra => 40 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 0) 16) rfl rfl rfl 1 (by decide) _ cpu33 [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33];exact b33
  have cpu34 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s34 = (put s34 1 (addr (slash a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s34 = _
    rw [addRegStep,r33 0 (by decide) (by decide),r32 0 (by decide) (by decide),g0,x33]
    exact congrArg (fun w => (put s34 1 w).advancePC) (plusAddr (a.state) (slashOffset a.preset) (slash a 0) (by unfold slash;omega))
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := register ha h34 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  have cpu35 : e.prog.evalInst (movZ 4 (match a.mode with | .phase0 => 8192 | .altair => 8192 | .bellatrix => 8192 | .electra => 8192 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64)) s35 = (put s35 4 (addr (window a.preset))).advancePC := by
    rw [movZStep];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := register ha h35 (by decide)
    (op:=movZ 4 (match a.mode with | .phase0 => 8192 | .altair => 8192 | .bellatrix => 8192 | .electra => 8192 | .smallAltair => 64 | .smallBellatrix => 64 | .smallElectra => 64)) rfl rfl rfl 4 (by decide) _ cpu35 [] (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  have cpu36 : e.prog.evalInst (movZ 8 0x0) s36 = (put s36 8 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op:=movZ 8 0x0) rfl rfl rfl 8 (by decide) _ cpu36 [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36];exact b36
  exact ⟨_,
    h37,
    ((((p32.join p33).join p34).join p35).join p36),
    b37,
    (by rw [r36 0 (by decide) (by decide), r35 0 (by decide) (by decide), r34 0 (by decide) (by decide), r33 0 (by decide) (by decide), r32 0 (by decide) (by decide), g0]),
    (by rw [r36 3 (by decide) (by decide), r35 3 (by decide) (by decide), r34 3 (by decide) (by decide), r33 3 (by decide) (by decide), r32 3 (by decide) (by decide), g3]),
    (by rw [r36 10 (by decide) (by decide), r35 10 (by decide) (by decide), r34 10 (by decide) (by decide), r33 10 (by decide) (by decide), r32 10 (by decide) (by decide), g10]),
    (by rw [r36 7 (by decide) (by decide), r35 7 (by decide) (by decide), r34 7 (by decide) (by decide), r33 7 (by decide) (by decide), r32 7 (by decide) (by decide), g7]),
    (by rw [r36 4 (by decide) (by decide),x35];rfl),
    (by rw [r36 1 (by decide) (by decide), r35 1 (by decide) (by decide), x34]),
    x36⟩

end Lantern.Proofs.ARM64.ProcessSlashings
