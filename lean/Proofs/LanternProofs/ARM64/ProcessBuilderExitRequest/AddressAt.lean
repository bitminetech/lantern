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

def addressatLog (e : Env) (a : Args) (idx : Nat) (k : Nat) : List Event := [
    ev e 34,
    ev e 35 (rd (record a idx+49+k) 1),
    ev e 36,
    ev e 37 (rd (a.request+k) 1),
    ev e 38,
    ev e 39]


theorem runAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k))
    (orig : s.mem.read8 = m)
    (h : Ready e 34 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (k)) :
    ∃ t, Ready e (if byte a idx k ≠ source a k then 80 else 40) t ∧
      Segment e s t (addressatLog e a idx k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (k) := by
  let s34 := s
  have h34 : Ready e 34 s34 := h
  have b34 : s34.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hk⟩ := hp
  have cpu34 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 5) (r 7) .LSL 0) s34 = (put s34 8 (addr (record a idx+k))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 5) (r 7)) s34 = _
    rw [addRegStep,g5,g7]
    exact congrArg (fun w => (put s34 8 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := register ha h34 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 5) (r 7) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34]
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := readOne ha h35 (by decide) 8 8 49 (by decide) rfl
    (addressSpan he hi hk).fit (addressSpan he hi hk).rd
    (by rw [x34];exact plusAddr _ 49 _ (by omega)) (byte a idx k) (by rw [b35,orig];exact readByte (he.addresses idx hi) hk)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  have cpu36 : e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 1) (r 7) .LSL 0) s36 = (put s36 9 (addr (a.request+k))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 9) (r 1) (r 7)) s36 = _
    rw [addRegStep,r35 1 (by decide) (by decide),r34 1 (by decide) (by decide),g1,r35 7 (by decide) (by decide),r34 7 (by decide) (by decide),g7]
    exact congrArg (fun w => (put s36 9 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op:=.addSubShift .W64 .ADD (r 9) (r 1) (r 7) .LSL 0) rfl rfl rfl 9 (by decide) _ cpu36 [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36];exact b36
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := readOne ha h37 (by decide) 9 9 0 (by decide) rfl
    (sourceSpan he hk).fit (sourceSpan he hk).rd
    (by rw [x36];exact plusAddr _ 0 _ rfl) (source a k) (by rw [b37,orig];exact readByte he.source hk)
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  obtain ⟨s39,h39,p38,flags38,m38,r38⟩ := compareStep ha h38 (by decide) 8 9 rfl
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  obtain ⟨s40,h40,p39,m39,r39⟩ := branch ha h39 (by decide) (j:=80) .NE (164)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (byte a idx k ≠ source a k)
    (by rw [flags38,r37 8 (by decide) (by decide),r36 8 (by decide) (by decide),x35,x37];simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by have := (a.builder idx).executionAddress[k]!.toNat_lt;unfold byte;omega) (by have := a.query.sourceAddress[k]!.toNat_lt;unfold source;omega))
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  exact ⟨_,
    h40,
    (((((p34.join p35).join p36).join p37).join p38).join p39),
    b40,
    (by rw [r39 0, r38 0, r37 0 (by decide) (by decide), r36 0 (by decide) (by decide), r35 0 (by decide) (by decide), r34 0 (by decide) (by decide), g0]),
    (by rw [r39 1, r38 1, r37 1 (by decide) (by decide), r36 1 (by decide) (by decide), r35 1 (by decide) (by decide), r34 1 (by decide) (by decide), g1]),
    (by rw [r39 2, r38 2, r37 2 (by decide) (by decide), r36 2 (by decide) (by decide), r35 2 (by decide) (by decide), r34 2 (by decide) (by decide), g2]),
    (by rw [r39 4, r38 4, r37 4 (by decide) (by decide), r36 4 (by decide) (by decide), r35 4 (by decide) (by decide), r34 4 (by decide) (by decide), g4]),
    (by rw [r39 5, r38 5, r37 5 (by decide) (by decide), r36 5 (by decide) (by decide), r35 5 (by decide) (by decide), r34 5 (by decide) (by decide), g5]),
    (by rw [r39 6, r38 6, r37 6 (by decide) (by decide), r36 6 (by decide) (by decide), r35 6 (by decide) (by decide), r34 6 (by decide) (by decide), g6]),
    (by rw [r39 7, r38 7, r37 7 (by decide) (by decide), r36 7 (by decide) (by decide), r35 7 (by decide) (by decide), r34 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
