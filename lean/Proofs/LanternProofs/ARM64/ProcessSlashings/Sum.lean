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
def sumLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 21 (rd (record a idx+80) 8),
    ev e 22,
    ev e 23]


theorem runSum (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (hi : idx < a.validators)
    (small : acc < 2^64)
    (h : Ready e 21 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if 2^64 ≤ acc+(a.effective idx).toNat then 97 else 24) t ∧
      Segment e s t (sumLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc+(a.effective idx).toNat) := by
  let s21 := s
  have h21 : Ready e 21 s21 := h
  have b21 : s21.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := readAt ha h21 (by decide) 8 1 80 (by decide) rfl
    (inRead ha h21 (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=80);omega) ((a.effective idx).toNat) (by rw [b21,orig];exact effectiveRead he idx hi)
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21]

  let ps := (AddWithCarry64 (get s22 7) (get s22 8) false).2
  let s23 := ((put s22 7 (addr (acc+(a.effective idx).toNat))).setPState ps).advancePC
  have g7next : get s22 7 = addr acc := (r21 7 (by decide) (by decide)).trans g7
  have cpu : e.prog.evalInst (regOp .ADDS (r 7) (r 7) (r 8)) s22 = s23 := by
    have z : get s22 7 + get s22 8 = addr (acc+(a.effective idx).toNat) := by
      rw [g7next,x21];exact (BitVec.ofNat_add _ _).symm
    simp [s23,ps,regOp,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
      State.readReg,State.writeReg,addWithCarry64_false_res]
    rw [← z]
  have r22 (j : Nat) (hj : j < 31) (ne : j ≠ 7) : get s23 j = get s22 j := by
    change get (put s22 7 _) j = _
    apply getPutOther
    intro eq
    have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  have h23 : Ready e 23 s23 :=
    ⟨forward (s:=(put s22 7 (addr (acc+(a.effective idx).toNat))).setPState ps) h22.pc,h22.running,h22.sp,
      fun j l r => (r22 j (by omega) (by omega)).trans (h22.saved j l r),h22.stable⟩
  have p22 := one ha h22 (by decide) (op:=regOp .ADDS (r 7) (r 7) (r 8)) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have m22 : s23.mem.read8 = s22.mem.read8 := rfl
  have x22 : get s23 7 = addr (acc+(a.effective idx).toNat) := by
    change get (put s22 7 _) 7 = _
    apply getPutSame
    decide
  have b23 : s23.mem.read8 = s.mem.read8 := by rw [m22];exact b22
  obtain ⟨s24,h24,p23,m23,r23⟩ := branch ha h23 (by decide) (j:=97) .CS 296
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (2^64 ≤ acc+(a.effective idx).toNat)
    (by change ps.c = true ↔ _;rw [addWithCarry64_false_c,g7next,x21,addrVal small,addrVal (a.effective idx).toNat_lt,decide_eq_true_eq])
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23];exact b23
  exact ⟨_,
    h24,
    ((p21.join p22).join p23),
    b24,
    (by rw [r23 0, r22 0 (by decide) (by decide), r21 0 (by decide) (by decide), g0]),
    (by rw [r23 3, r22 3 (by decide) (by decide), r21 3 (by decide) (by decide), g3]),
    (by rw [r23 10, r22 10 (by decide) (by decide), r21 10 (by decide) (by decide), g10]),
    (by rw [r23 4, r22 4 (by decide) (by decide), r21 4 (by decide) (by decide), g4]),
    (by rw [r23 1, r22 1 (by decide) (by decide), r21 1 (by decide) (by decide), g1]),
    (by rw [r23 2, r22 2 (by decide) (by decide), r21 2 (by decide) (by decide), g2]),
    (by rw [r23 7, x22])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
