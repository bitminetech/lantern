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
def multiplyLog (e : Env) (_a : Args) : List Event := [
    ev e 43,
    ev e 44,
    ev e 45]


theorem runMultiply (ha : admitted e m a) (_he : Entry m a)
    (small : raw a < 2^64)
    (h : Ready e 43 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g8 : get s 8 = addr (raw a)) :
    ∃ t, Ready e (if 2^64 ≤ scaled a then 97 else 46) t ∧
      Segment e s t (multiplyLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 8 = addr (raw a) ∧
      get t 6 = addr (factor a.preset a.fork) := by
  let s43 := s
  have h43 : Ready e 43 s43 := h
  have b43 : s43.mem.read8 = s.mem.read8 := rfl
  have cpu43 : e.prog.evalInst (movZ 6 (match a.mode with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3)) s43 = (put s43 6 (addr (factor a.preset a.fork))).advancePC := by
    rw [movZStep];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=movZ 6 (match a.mode with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3)) rfl rfl rfl 6 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43]
  have cpu44 : e.prog.evalInst (.dataProc3 .W64 .UMULH (r 2) (r 8) (r 6) .xzr) s44 = (put s44 2 (addr (scaled a / 2^64))).advancePC := by
    change (put s44 2 ((((get s44 8).zeroExtend 128 * (get s44 6).zeroExtend 128) >>> 64).truncate 64)).advancePC = _
    rw [umulh_val,r43 8 (by decide) (by decide),g8,x43,addrVal small,addrVal (asFactor a)];rfl
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op:=.dataProc3 .W64 .UMULH (r 2) (r 8) (r 6) .xzr) rfl rfl rfl 2 (by decide) _ cpu44 [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44];exact b44
  obtain ⟨s46,h46,p45,m45,r45⟩ := cbnz ha h45 (by decide) (j:=97) 2 (208)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ scaled a)
    (by rw [x44];exact scaledHigh a small)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  exact ⟨_,
    h46,
    ((p43.join p44).join p45),
    b46,
    (by rw [r45 0, r44 0 (by decide) (by decide), r43 0 (by decide) (by decide), g0]),
    (by rw [r45 3, r44 3 (by decide) (by decide), r43 3 (by decide) (by decide), g3]),
    (by rw [r45 10, r44 10 (by decide) (by decide), r43 10 (by decide) (by decide), g10]),
    (by rw [r45 7, r44 7 (by decide) (by decide), r43 7 (by decide) (by decide), g7]),
    (by rw [r45 8, r44 8 (by decide) (by decide), r43 8 (by decide) (by decide), g8]),
    (by rw [r45 6, r44 6 (by decide) (by decide), x43])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
