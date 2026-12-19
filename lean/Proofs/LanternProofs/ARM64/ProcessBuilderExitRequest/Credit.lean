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

def creditLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    ev e 54 (rd (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+24) 8),
    ev e 55,
    ev e 56]


theorem runCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc))
    (orig : s.mem.read8 = m)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.state+a.start+40*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.count-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if 2^64 ≤ acc+(item a false pos).amount.toNat then 83 else 57) t ∧
      Segment e s t (creditLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.state+a.start+40*pos) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.count-pos) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc+(item a false pos).amount.toNat) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := readAt ha h54 (by decide) 8 1 24 (by decide) rfl
    (inRead ha h54 (amountSpan he (pay:=false) hj).fit (amountSpan he (pay:=false) hj).rd)
    (by rw [g1];exact plusAddr _ 24 _ rfl) ((item a false pos).amount.toNat) (by rw [b54,orig];exact (he.queued false pos hj).1)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  let ps := (AddWithCarry64 (get s55 7) (get s55 8) false).2
  let s56 := ((put s55 7 (addr (acc+(item a false pos).amount.toNat))).setPState ps).advancePC
  have gNext : get s55 7 = addr (acc) := (by rw [r54 7 (by decide) (by decide), g7])
  have cpu : e.prog.evalInst (regOp .ADDS (r 7) (r 7) (r 8)) s55 = s56 := by
    have z : get s55 7 + get s55 8 = addr (acc+(item a false pos).amount.toNat) := by
      rw [gNext,x54];exact (BitVec.ofNat_add _ _).symm
    simp [s56,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have r55 (j : Nat) (hj : j < 31) (ne : j ≠ 7) : get s56 j = get s55 j := by
    change get (put s55 7 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h56 : Ready e 56 s56 :=
    ⟨forward (s:=(put s55 7 (addr (acc+(item a false pos).amount.toNat))).setPState ps) h55.pc,h55.running,h55.sp,
      fun j l r => (r55 j (by omega) (by omega)).trans (h55.saved j l r),h55.stable⟩
  have p55 := one ha h55 (by decide) (op:=regOp .ADDS (r 7) (r 7) (r 8)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have m55 : s56.mem.read8 = s55.mem.read8 := rfl
  have x55 : get s56 7 = addr (acc+(item a false pos).amount.toNat) := by
    change get (put s55 7 _) 7 = _
    apply getPutSame
    decide
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  obtain ⟨s57,h57,p56,m56,r56⟩ := branch ha h56 (by decide) (j:=83) .CS (108)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ acc+(item a false pos).amount.toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,gNext,x54,addrVal small,addrVal (UInt64.toNat_lt _),decide_eq_true_eq])
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  exact ⟨_,
    h57,
    ((p54.join p55).join p56),
    b57,
    (by rw [r56 0, r55 0 (by decide) (by decide), r54 0 (by decide) (by decide), g0]),
    (by rw [r56 1, r55 1 (by decide) (by decide), r54 1 (by decide) (by decide), g1]),
    (by rw [r56 2, r55 2 (by decide) (by decide), r54 2 (by decide) (by decide), g2]),
    (by rw [r56 3, r55 3 (by decide) (by decide), r54 3 (by decide) (by decide), g3]),
    (by rw [r56 4, r55 4 (by decide) (by decide), r54 4 (by decide) (by decide), g4]),
    (by rw [r56 5, r55 5 (by decide) (by decide), r54 5 (by decide) (by decide), g5]),
    (by rw [r56 6, r55 6 (by decide) (by decide), r54 6 (by decide) (by decide), g6]),
    (by rw [r56 7, x55])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
