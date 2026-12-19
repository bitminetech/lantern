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

def epochatLog (e : Env) (a : Args) (_idx : Nat) : List Event := [
    ev e 74 (rd (a.state+48) 8),
    ev e 75,
    ev e 76 (rd (a.config+1312) 8),
    ev e 77,
    ev e 78]


theorem runEpochAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.epochAt idx))
    (orig : s.mem.read8 = m)
    (h : Ready e 74 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx)) :
    ∃ t, Ready e (if 2^64 ≤ deadline a then 83 else 79) t ∧
      Segment e s t (epochatLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 8 = addr (deadline a) := by
  let s74 := s
  have h74 : Ready e 74 s74 := h
  have b74 : s74.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  obtain ⟨s75,h75,p74,x74,r74,m74⟩ := readAt ha h74 (by decide) 8 0 48 (by decide) rfl
    (inRead ha h74 (slotSpan he).fit (slotSpan he).rd)
    (by rw [g0];exact plusAddr _ 48 _ rfl) (a.slot.toNat) (by rw [b74,orig];exact he.slot)
  have b75 : s75.mem.read8 = s.mem.read8 := by rw [m74]
  have cpu75 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s75 = (put s75 8 (addr (epoch a))).advancePC := by
    rw [shiftSlot,x74,shiftEpoch]
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := register ha h75 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 8 (by decide) _ cpu75 [] (Event.mk.injEq .. |>.mpr ⟨h75.pc,h75.sp,rfl,rfl⟩)
  have b76 : s76.mem.read8 = s.mem.read8 := by rw [m75];exact b75
  obtain ⟨s77,h77,p76,x76,r76,m76⟩ := readAt ha h76 (by decide) 9 2 1312 (by decide) rfl
    (inRead ha h76 (delaySpan he).fit (delaySpan he).rd)
    (by rw [r75 2 (by decide) (by decide),r74 2 (by decide) (by decide),g2];exact plusAddr _ 1312 _ rfl) (a.delay.toNat) (by rw [b76,orig];exact he.delay)
  have b77 : s77.mem.read8 = s.mem.read8 := by rw [m76];exact b76
  let ps := (AddWithCarry64 (get s77 8) (get s77 9) false).2
  let s78 := ((put s77 8 (addr (epoch a+a.delay.toNat))).setPState ps).advancePC
  have gNext : get s77 8 = addr (epoch a) := (by rw [r76 8 (by decide) (by decide), x75])
  have cpu : e.prog.evalInst (regOp .ADDS (r 8) (r 8) (r 9)) s77 = s78 := by
    have z : get s77 8 + get s77 9 = addr (epoch a+a.delay.toNat) := by
      rw [gNext,x76];exact (BitVec.ofNat_add _ _).symm
    simp [s78,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have r77 (j : Nat) (hj : j < 31) (ne : j ≠ 8) : get s78 j = get s77 j := by
    change get (put s77 8 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h78 : Ready e 78 s78 :=
    ⟨forward (s:=(put s77 8 (addr (epoch a+a.delay.toNat))).setPState ps) h77.pc,h77.running,h77.sp,
      fun j l r => (r77 j (by omega) (by omega)).trans (h77.saved j l r),h77.stable⟩
  have p77 := one ha h77 (by decide) (op:=regOp .ADDS (r 8) (r 8) (r 9)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h77.pc,h77.sp,rfl,rfl⟩)
  have m77 : s78.mem.read8 = s77.mem.read8 := rfl
  have x77 : get s78 8 = addr (epoch a+a.delay.toNat) := by
    change get (put s77 8 _) 8 = _
    apply getPutSame
    decide
  have b78 : s78.mem.read8 = s.mem.read8 := by rw [m77];exact b77
  obtain ⟨s79,h79,p78,m78,r78⟩ := branch ha h78 (by decide) (j:=83) .CS (20)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ deadline a)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,gNext,x76,addrVal (epochLt a),addrVal (UInt64.toNat_lt _),decide_eq_true_eq];rfl)
  have b79 : s79.mem.read8 = s.mem.read8 := by rw [m78];exact b78
  exact ⟨_,
    h79,
    ((((p74.join p75).join p76).join p77).join p78),
    b79,
    (by rw [r78 4, r77 4 (by decide) (by decide), r76 4 (by decide) (by decide), r75 4 (by decide) (by decide), r74 4 (by decide) (by decide), g4]),
    (by rw [r78 5, r77 5 (by decide) (by decide), r76 5 (by decide) (by decide), r75 5 (by decide) (by decide), r74 5 (by decide) (by decide), g5]),
    (by rw [r78 8,x77];rfl)⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
