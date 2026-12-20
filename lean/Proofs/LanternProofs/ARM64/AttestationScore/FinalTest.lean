import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockFinalTest (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s w}, (backend e m a).finalTest w s →
    ∃ t, (if w < cap then (backend e m a).publish w t else (backend e m a).overflow t) ∧ (backend e m a).segment s t (ticksFinalTest .arm64) := by
  intro s w  hs
  let s300 := s
  obtain ⟨h300,arg0,arg1,arg2,mem⟩ := hs
  have cbnz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
      prog.evalInst (.cbz .W64 true (r d) off) s =
        if get s d ≠ 0 then s.setPC (s.pc + off) else s.advancePC := by
    simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

  by_cases ok : w < cap
  · simp only [ite_eq_left ok]
    have test : packed 0 w = 0 := by simp [packed,ok]
    let s304 := s300.advancePC
    have h304 : Ready e m a 76 s304 := h300.inc
    have p300 := one (t:=s304) ha h300 (by decide) (show (ops e a)[75]! = .cbz .W64 true (r 10) (16) from rfl) rfl rfl
      (by rw [cbnz,ite_eq_right (by rw [arg1,test];decide)]) .none (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
    have k300 : ∀ d, get s304 d = get s300 d := fun d => getPc s300 d _
    have m300 : s304.mem = s300.mem := memPC s300 _
    exact ⟨s304,⟨h304,
        ((k300 2).trans arg0),
        (((k300 11).trans arg2).trans (congrArg addr (Nat.mod_eq_of_lt ok))),
        (congrArg (fun b : Arm64.Memory => b.read8) m300).trans mem⟩,
      p300⟩
  · simp only [ite_eq_right ok]
    have test : packed 0 w = 1 := by simp [packed,ok]
    let s316 := s300.setPC (s300.pc+(16))
    have h316 : Ready e m a 79 s316 := h300.hop (16) (j:=79) rfl
    have p300 := one (t:=s316) ha h300 (by decide) (show (ops e a)[75]! = .cbz .W64 true (r 10) (16) from rfl) rfl rfl
      (by rw [cbnz,ite_eq_left (by rw [arg1,test];decide)]) .none (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
    have k300 : ∀ d, get s316 d = get s300 d := fun d => getPc s300 d _
    have m300 : s316.mem = s300.mem := memPC s300 _
    exact ⟨s316,⟨h316,
        (congrArg (fun b : Arm64.Memory => b.read8) m300).trans mem⟩,
      p300⟩

end Lantern.ARM64.AttestationScore
