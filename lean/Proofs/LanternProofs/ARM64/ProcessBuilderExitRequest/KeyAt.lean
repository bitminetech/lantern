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

def keyatLog (e : Env) (a : Args) (idx : Nat) (k : Nat) : List Event := [
    ev e 9,
    ev e 10 (rd (record a idx+k) 4),
    ev e 11,
    ev e 12 (rd (a.request+20+k) 4),
    ev e 13,
    ev e 14]


theorem runKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k))
    (orig : s.mem.read8 = m)
    (h : Ready e 9 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g3 : get s 3 = addr (a.size - idx))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (k)) :
    ∃ t, Ready e (if key a idx k ≠ want a k then 19 else 15) t ∧
      Segment e s t (keyatLog e a idx k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.size - idx) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (k) := by
  let s9 := s
  have h9 : Ready e 9 s9 := h
  have b9 : s9.mem.read8 = s.mem.read8 := rfl
  obtain ⟨hi,hk,le⟩ := hp
  have cpu9 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 5) (r 7) .LSL 0) s9 = (put s9 8 (addr (record a idx+k))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 5) (r 7)) s9 = _
    rw [addRegStep,g5,g7]
    exact congrArg (fun w => (put s9 8 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 5) (r 7) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9]
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := readPart8 ha h10 (by decide) rfl (keySpan he hi hk le)
    (by rw [x9];exact plusAddr _ 0 _ rfl) (key a idx k) (by rw [b10,orig];exact readKey (he.keys idx hi) le)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  have cpu11 : e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 1) (r 7) .LSL 0) s11 = (put s11 9 (addr (a.request+k))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 9) (r 1) (r 7)) s11 = _
    rw [addRegStep,r10 1 (by decide) (by decide),r9 1 (by decide) (by decide),g1,r10 7 (by decide) (by decide),r9 7 (by decide) (by decide),g7]
    exact congrArg (fun w => (put s11 9 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=.addSubShift .W64 .ADD (r 9) (r 1) (r 7) .LSL 0) rfl rfl rfl 9 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := readPart9 ha h12 (by decide) rfl (wantSpan he hk le)
    (by rw [x11];exact plusAddr _ 20 _ (by omega)) (want a k) (by rw [b12,orig];exact readKey he.key le)
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  obtain ⟨s14,h14,p13,flags13,m13,r13⟩ := compareStep ha h13 (by decide) 8 9 rfl
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  obtain ⟨s15,h15,p14,m14,r14⟩ := branch ha h14 (by decide) (j:=19) .NE (20)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (key a idx k ≠ want a k)
    (by rw [flags13,r12 8 (by decide) (by decide),r11 8 (by decide) (by decide),x10,x12];simp only [ConditionHolds,subZ,Bool.not_eq_true',beq_eq_false_iff_ne];exact subNe (by have := packLt (a.builder idx).pubkey.bytes k;unfold key;omega) (by have := packLt a.query.pubkey.bytes k;unfold want;omega))
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14];exact b14
  exact ⟨_,
    h15,
    (((((p9.join p10).join p11).join p12).join p13).join p14),
    b15,
    (by rw [r14 0, r13 0, r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), g0]),
    (by rw [r14 1, r13 1, r12 1 (by decide) (by decide), r11 1 (by decide) (by decide), r10 1 (by decide) (by decide), r9 1 (by decide) (by decide), g1]),
    (by rw [r14 2, r13 2, r12 2 (by decide) (by decide), r11 2 (by decide) (by decide), r10 2 (by decide) (by decide), r9 2 (by decide) (by decide), g2]),
    (by rw [r14 3, r13 3, r12 3 (by decide) (by decide), r11 3 (by decide) (by decide), r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), g3]),
    (by rw [r14 4, r13 4, r12 4 (by decide) (by decide), r11 4 (by decide) (by decide), r10 4 (by decide) (by decide), r9 4 (by decide) (by decide), g4]),
    (by rw [r14 5, r13 5, r12 5 (by decide) (by decide), r11 5 (by decide) (by decide), r10 5 (by decide) (by decide), r9 5 (by decide) (by decide), g5]),
    (by rw [r14 6, r13 6, r12 6 (by decide) (by decide), r11 6 (by decide) (by decide), r10 6 (by decide) (by decide), r9 6 (by decide) (by decide), g6]),
    (by rw [r14 7, r13 7, r12 7 (by decide) (by decide), r11 7 (by decide) (by decide), r10 7 (by decide) (by decide), r9 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
