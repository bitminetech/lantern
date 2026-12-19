import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def genesisLog (e : Env) (a : Args) : List Event := [
    ev e 12 (rd (a.state+48) 8),
    ev e 13,
    ev e 14]


theorem runGenesis (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 0)
    (h : Ready e 12 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.config))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e (if current a = 0 then 75 else 15) t ∧
      Segment e s t (genesisLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.config) ∧
      get t 3 = addr (a.out) ∧
      get t 7 = addr (a.validators) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (current a) := by
  let s12 := s
  have h12 : Ready e 12 s12 := h
  have b12 : s12.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := readAt ha h12 (by decide) 4 0 48 (by decide) rfl
    (inRead ha h12 (slotSpan he).fit (slotSpan he).rd)
    (by rw [g0];exact (BitVec.ofNat_add (a.state) 48).symm) (a.slot.toNat) (by rw [b12];exact (read.read (Nat.zero_le _) (slotSpan he).toInput).trans he.validators.slotEq)
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12]
  have cpu13 : e.prog.evalInst (.bitfield .W64 .UBFM (r 4) (r 4) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s13 = (put s13 4 (addr (current a))).advancePC := by
    rw [shiftSlot,x12,slotShift]
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := register ha h13 (by decide)
    (op:=.bitfield .W64 .UBFM (r 4) (r 4) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 4 (by decide) _ cpu13 [] (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  obtain ⟨s15,h15,p14,m14,r14⟩ := cbz ha h14 (by decide) (j:=75) 4 244
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (current a = 0)
    (by rw [x13];exact addrZero (currentLt a))
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14];exact b14
  exact ⟨_,
    h15,
    ((p12.join p13).join p14),
    b15,
    (by rw [r14 0, r13 0 (by decide) (by decide), r12 0 (by decide) (by decide), g0]),
    (by rw [r14 1, r13 1 (by decide) (by decide), r12 1 (by decide) (by decide), g1]),
    (by rw [r14 3, r13 3 (by decide) (by decide), r12 3 (by decide) (by decide), g3]),
    (by rw [r14 7, r13 7 (by decide) (by decide), r12 7 (by decide) (by decide), g7]),
    (by rw [r14 10, r13 10 (by decide) (by decide), r12 10 (by decide) (by decide), g10]),
    (by rw [r14 4, x13])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
