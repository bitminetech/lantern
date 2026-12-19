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
def forkLog (e : Env) (_a : Args) : List Event := [
    ev e 50,
    ev e 51,
    ev e 52,
    ev e 53,
    ev e 54]


theorem runFork (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 50 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g8 : get s 8 = addr (adjusted a)) :
    ∃ t, Ready e (if modern a.fork = false then 58 else 55) t ∧
      Segment e s t (forkLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 11 = addr (1000000000) ∧
      get t 6 = addr (adjusted a) := by
  let s50 := s
  have h50 : Ready e 50 s50 := h
  have b50 : s50.mem.read8 = s.mem.read8 := rfl
  have cpu50 : e.prog.evalInst (.logicalShift .W64 .ORR (r 6) .xzr (r 8) .LSL 0) s50 = (put s50 6 (addr (adjusted a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 6) .xzr (r 8) .LSL 0) s50 = (put s50 6 (get s50 8)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s50.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g8]
  obtain ⟨s51,h51,p50,x50,r50,m50⟩ := register ha h50 (by decide)
    (op:=.logicalShift .W64 .ORR (r 6) .xzr (r 8) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu50 [] (Event.mk.injEq .. |>.mpr ⟨h50.pc,h50.sp,rfl,rfl⟩)
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50]
  have cpu51 : e.prog.evalInst (movZ 11 0xca00) s51 = (put s51 11 (addr ((1000000000) % 65536))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op:=movZ 11 0xca00) rfl rfl rfl 11 (by decide) _ cpu51 [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51];exact b51
  have cpu52 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) 15258 16) s52 = (put s52 11 (addr (1000000000))).advancePC := by
    change (put s52 11 ((get s52 11 &&& ~~~((0xffff#64) <<< 16)) |||
      ((15258 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x51];rfl
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) 15258 16) rfl rfl rfl 11 (by decide) _ cpu52 [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52];exact b52
  have cpu53 : e.prog.evalInst (movZ 2 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1)) s53 = (put s53 2 (addr (forkBit a))).advancePC := by
    rw [movZStep];unfold forkBit;unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := register ha h53 (by decide)
    (op:=movZ 2 (match a.mode with | .phase0 => 0 | .altair => 0 | .bellatrix => 0 | .electra => 1 | .smallAltair => 0 | .smallBellatrix => 0 | .smallElectra => 1)) rfl rfl rfl 2 (by decide) _ cpu53 [] (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53];exact b53
  obtain ⟨s55,h55,p54,m54,r54⟩ := cbz ha h54 (by decide) (j:=58) 2 (16)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (modern a.fork = false)
    (by rw [x53];exact forkZero a)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54];exact b54
  exact ⟨_,
    h55,
    ((((p50.join p51).join p52).join p53).join p54),
    b55,
    (by rw [r54 0, r53 0 (by decide) (by decide), r52 0 (by decide) (by decide), r51 0 (by decide) (by decide), r50 0 (by decide) (by decide), g0]),
    (by rw [r54 3, r53 3 (by decide) (by decide), r52 3 (by decide) (by decide), r51 3 (by decide) (by decide), r50 3 (by decide) (by decide), g3]),
    (by rw [r54 10, r53 10 (by decide) (by decide), r52 10 (by decide) (by decide), r51 10 (by decide) (by decide), r50 10 (by decide) (by decide), g10]),
    (by rw [r54 7, r53 7 (by decide) (by decide), r52 7 (by decide) (by decide), r51 7 (by decide) (by decide), r50 7 (by decide) (by decide), g7]),
    (by rw [r54 11, r53 11 (by decide) (by decide), x52]),
    (by rw [r54 6, r53 6 (by decide) (by decide), r52 6 (by decide) (by decide), r51 6 (by decide) (by decide), x50])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
