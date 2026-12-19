import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def scratchLog (e : Env) (a : Args) : List Event := [
    ev e 9,
    ev e 10 (rd (a.scratch) 8),
    ev e 11,
    ev e 12]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (h : Ready e 9 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.bitPtr))
    (g2 : get s 2 = addr (a.epochPtr))
    (g3 : get s 3 = addr (a.scratch))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a))
    (g8 : get s 8 = addr (extent a)) :
    ∃ t, Ready e (if a.capacity < need a then 61 else 13) t ∧
      Segment e s t (scratchLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.bitPtr) ∧
      get t 2 = addr (a.epochPtr) ∧
      get t 3 = addr (a.scratch) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) := by
  let s9 := s
  have h9 : Ready e 9 s9 := h
  have b9 : s9.mem.read8 = s.mem.read8 := rfl
  have cpu9 : e.prog.evalInst (.addSubImm .W64 .ADD (r 8) (r 8) 256 true) s9 = (put s9 8 (addr (need a))).advancePC := by
    change (put s9 8 (AddWithCarry64 (get s9 8) 1048576 false).1).advancePC = _
    rw [g8,addWithCarry64_false_res]
    exact congrArg (fun w => (put s9 8 w).advancePC) (BitVec.ofNat_add (extent a) 1048576).symm
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=.addSubImm .W64 .ADD (r 8) (r 8) 256 true) rfl rfl rfl 8 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9]
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := readAt ha h10 (by decide) 10 3 0 (by decide) rfl
    (inRead ha h10 (scratchSpan he).fit (scratchSpan he).rd)
    (by rw [r9 3 (by decide) (by decide),g3];exact BitVec.add_zero _) (a.capacity) (by rw [b10];exact (read.read he (scratchSpan he).toInput).trans he.size)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  obtain ⟨s12,h12,p11,flags11,m11,r11⟩ := compareStep ha h11 (by decide) 10 8 rfl
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  obtain ⟨s13,h13,p12,m12,r12⟩ := branch ha h12 (by decide) (j:=61) .CC 196
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.capacity < need a)
    (by rw [flags11,subZero,x10,r10 8 (by decide) (by decide),x9,addrVal he.capacityLt,addrVal (sizeLt he)])
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  exact ⟨_,
    h13,
    (((p9.join p10).join p11).join p12),
    b13,
    (by rw [r12 0, r11 0, r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), g0]),
    (by rw [r12 1, r11 1, r10 1 (by decide) (by decide), r9 1 (by decide) (by decide), g1]),
    (by rw [r12 2, r11 2, r10 2 (by decide) (by decide), r9 2 (by decide) (by decide), g2]),
    (by rw [r12 3, r11 3, r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), g3]),
    (by rw [r12 4, r11 4, r10 4 (by decide) (by decide), r9 4 (by decide) (by decide), g4]),
    (by rw [r12 5, r11 5, r10 5 (by decide) (by decide), r9 5 (by decide) (by decide), g5]),
    (by rw [r12 9, r11 9, r10 9 (by decide) (by decide), r9 9 (by decide) (by decide), g9])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
