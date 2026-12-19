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

def paycreditLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    ev e 67 (rd (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+24) 8),
    ev e 68,
    ev e 69]


theorem runPayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc))
    (orig : s.mem.read8 = m)
    (h : Ready e 67 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (payBase a+56*pos))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (length a-pos))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if 2^64 ≤ acc+(item a true pos).amount.toNat then 83 else 70) t ∧
      Segment e s t (paycreditLog e a idx pos acc) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (payBase a+56*pos) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (length a-pos) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (acc+(item a true pos).amount.toNat) := by
  let s67 := s
  have h67 : Ready e 67 s67 := h
  have b67 : s67.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  obtain ⟨s68,h68,p67,x67,r67,m67⟩ := readAt ha h67 (by decide) 8 1 32 (by decide) rfl
    (inRead ha h67 (amountSpan he (pay:=true) hj).fit (amountSpan he (pay:=true) hj).rd)
    (by rw [g1];exact plusAddr _ 32 _ (by rfl)) ((item a true pos).amount.toNat) (by rw [b67,orig];exact (he.queued true pos hj).1)
  have b68 : s68.mem.read8 = s.mem.read8 := by rw [m67]
  let ps := (AddWithCarry64 (get s68 7) (get s68 8) false).2
  let s69 := ((put s68 7 (addr (acc+(item a true pos).amount.toNat))).setPState ps).advancePC
  have gNext : get s68 7 = addr (acc) := (by rw [r67 7 (by decide) (by decide), g7])
  have cpu : e.prog.evalInst (regOp .ADDS (r 7) (r 7) (r 8)) s68 = s69 := by
    have z : get s68 7 + get s68 8 = addr (acc+(item a true pos).amount.toNat) := by
      rw [gNext,x67];exact (BitVec.ofNat_add _ _).symm
    simp [s69,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have r68 (j : Nat) (hj : j < 31) (ne : j ≠ 7) : get s69 j = get s68 j := by
    change get (put s68 7 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h69 : Ready e 69 s69 :=
    ⟨forward (s:=(put s68 7 (addr (acc+(item a true pos).amount.toNat))).setPState ps) h68.pc,h68.running,h68.sp,
      fun j l r => (r68 j (by omega) (by omega)).trans (h68.saved j l r),h68.stable⟩
  have p68 := one ha h68 (by decide) (op:=regOp .ADDS (r 7) (r 7) (r 8)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have m68 : s69.mem.read8 = s68.mem.read8 := rfl
  have x68 : get s69 7 = addr (acc+(item a true pos).amount.toNat) := by
    change get (put s68 7 _) 7 = _
    apply getPutSame
    decide
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68];exact b68
  obtain ⟨s70,h70,p69,m69,r69⟩ := branch ha h69 (by decide) (j:=83) .CS (56)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ acc+(item a true pos).amount.toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,gNext,x67,addrVal small,addrVal (UInt64.toNat_lt _),decide_eq_true_eq])
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69];exact b69
  exact ⟨_,
    h70,
    ((p67.join p68).join p69),
    b70,
    (by rw [r69 0, r68 0 (by decide) (by decide), r67 0 (by decide) (by decide), g0]),
    (by rw [r69 1, r68 1 (by decide) (by decide), r67 1 (by decide) (by decide), g1]),
    (by rw [r69 2, r68 2 (by decide) (by decide), r67 2 (by decide) (by decide), g2]),
    (by rw [r69 3, r68 3 (by decide) (by decide), r67 3 (by decide) (by decide), g3]),
    (by rw [r69 4, r68 4 (by decide) (by decide), r67 4 (by decide) (by decide), g4]),
    (by rw [r69 5, r68 5 (by decide) (by decide), r67 5 (by decide) (by decide), g5]),
    (by rw [r69 6, r68 6 (by decide) (by decide), r67 6 (by decide) (by decide), g6]),
    (by rw [r69 7, x68])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
