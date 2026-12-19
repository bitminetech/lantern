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
def recentLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 37 (rd (slash a idx) 8),
    ev e 38,
    ev e 39]


theorem runRecent (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (_hi : idx < window a.preset)
    (small : acc < 2^64)
    (h : Ready e 37 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g4 : get s 4 = addr (window a.preset - idx))
    (g1 : get s 1 = addr (slash a idx))
    (g8 : get s 8 = addr (acc)) :
    ∃ t, Ready e (if 2^64 ≤ acc+(a.slashes idx).toNat then 97 else 40) t ∧
      Segment e s t (recentLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 4 = addr (window a.preset - idx) ∧
      get t 1 = addr (slash a idx) ∧
      get t 8 = addr (acc+(a.slashes idx).toNat) := by
  let s37 := s
  have h37 : Ready e 37 s37 := h
  have b37 : s37.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := readAt ha h37 (by decide) 5 1 0 (by decide) rfl
    (inRead ha h37 (slashSpan he (i:=idx) (by omega)).fit (slashSpan he (i:=idx) (by omega)).rd)
    (by rw [g1];exact BitVec.add_zero _) ((a.slashes idx).toNat) (by rw [b37,orig];exact he.slashes idx (by omega))
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37]

  let ps := (AddWithCarry64 (get s38 8) (get s38 5) false).2
  let s39 := ((put s38 8 (addr (acc+(a.slashes idx).toNat))).setPState ps).advancePC
  have g8next : get s38 8 = addr acc := (r37 8 (by decide) (by decide)).trans g8
  have cpu : e.prog.evalInst (regOp .ADDS (r 8) (r 8) (r 5)) s38 = s39 := by
    have z : get s38 8 + get s38 5 = addr (acc+(a.slashes idx).toNat) := by
      rw [g8next,x37];exact (BitVec.ofNat_add _ _).symm
    simp [s39,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have r38 (j : Nat) (hj : j < 31) (ne : j ≠ 8) : get s39 j = get s38 j := by
    change get (put s38 8 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h39 : Ready e 39 s39 :=
    ⟨forward (s:=(put s38 8 (addr (acc+(a.slashes idx).toNat))).setPState ps) h38.pc,h38.running,h38.sp,
      fun j l r => (r38 j (by omega) (by omega)).trans (h38.saved j l r),h38.stable⟩
  have p38 := one ha h38 (by decide) (op:=regOp .ADDS (r 8) (r 8) (r 5)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h38.pc,h38.sp,rfl,rfl⟩)
  have m38 : s39.mem.read8 = s38.mem.read8 := rfl
  have x38 : get s39 8 = addr (acc+(a.slashes idx).toNat) := by
    change get (put s38 8 _) 8 = _
    apply getPutSame
    decide
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  obtain ⟨s40,h40,p39,m39,r39⟩ := branch ha h39 (by decide) (j:=97) .CS 232
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ acc+(a.slashes idx).toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,g8next,x37,addrVal small,addrVal (a.slashes idx).toNat_lt,decide_eq_true_eq])
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  exact ⟨_,
    h40,
    ((p37.join p38).join p39),
    b40,
    (by rw [r39 0, r38 0 (by decide) (by decide), r37 0 (by decide) (by decide), g0]),
    (by rw [r39 3, r38 3 (by decide) (by decide), r37 3 (by decide) (by decide), g3]),
    (by rw [r39 10, r38 10 (by decide) (by decide), r37 10 (by decide) (by decide), g10]),
    (by rw [r39 7, r38 7 (by decide) (by decide), r37 7 (by decide) (by decide), g7]),
    (by rw [r39 4, r38 4 (by decide) (by decide), r37 4 (by decide) (by decide), g4]),
    (by rw [r39 1, r38 1 (by decide) (by decide), r37 1 (by decide) (by decide), g1]),
    (by rw [r39 8, x38])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
