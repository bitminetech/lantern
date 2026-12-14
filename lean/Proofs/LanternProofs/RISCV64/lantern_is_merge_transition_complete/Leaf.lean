import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Calls

/-! Connect each genuine RV64 call/return pair to the checked aligned pointer ABI. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference

set_option maxRecDepth 12000

def leafEnv (base : Addr) (off : Nat) (m : SailMachine) (s : CPU) : Env :=
  let cpu := calledState base off s
  { sail := m
    cpu := cpu
    base := leafBase base
    textBytes := 52
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees ramWindowPred m cpu
    board := ScalarBoard m
    placed := lantern_all_zero.Placed ramWindowPred (leafBase base) cpu.mem
    imageRead := ∀ q, Lantern.Reference.Within (leafBase base).toNat 52 q →
      ramWindowPred q 1 = true
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := lantern_all_zero.SailWalk ramWindowPred }

theorem leafMatching (base : Addr) (off : Nat) (m : SailMachine) (s : CPU) :
    lantern_all_zero.Match (leafEnv base off m s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro q h
  exact of_decide_eq_true h

private theorem finalAgrees
    {iRet : instruction → Bool} {accesses : CPU → instruction → List DataAccess}
    {step : CPU → instruction → CPU} {canRead : Addr → Nat → Bool}
    {m f : SailMachine} {s t : CPU} {evs : List Event}
    (h : GenericSailWalk iRet accesses step canRead m s f t evs) :
    StateAgrees canRead f t := by
  induction h with
  | last _ _ _ ha => exact ha
  | step _ _ _ _ _ ih => exact ih

/-- The actual leaf retirements start after the linked AUIPC/JALR sequence. Its
return point, status, result bytes, and ordered observations are facts from
the existing checked leaf, with no unconstrained callee execution. -/
theorem runLinkedLeaf {base : Addr} {p : Preset} {m : SailMachine} {s : CPU} {off : Nat}
    (win : RAMWindow base (linkedBytes p).size) (align : base.toNat % 2 = 0)
    (leafAlign : (leafBase base).toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : wrapperLoaded p base s) (hsite : off ∈ callSites p)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (args : AllZero.Args)
    (harg : AllZero.Entry (calledState base off s).mem args)
    (ready : ∀ m₂, ScalarBoard m₂ → StateAgrees ramWindowPred m₂ (calledState base off s) →
      Admissible (AllZero.argsList args) 0
        (AllZero.readable (calledState base off s).mem args)
        (AllZero.writable (calledState base off s).mem args)
        (leafEnv base off m₂ s) (calledState base off s).mem) :
    ∃ (m₁ m₂ : SailMachine) (f : Final),
      stepScalar.run m = .ok (some auipc) m₁ ∧
      stepScalar.run m₁ = .ok (some (jalr off)) m₂ ∧
      lantern_all_zero.SailWalk ramWindowPred m₂ (calledState base off s) f.sail f.cpu
        (lantern_all_zero.events (leafEnv base off m₂ s) args
          (AllZero.count (calledState base off s).mem args)) ∧
      ScalarBoard f.sail ∧ StateAgrees ramWindowPred f.sail f.cpu ∧
      f.cpu.pc = base + BitVec.ofNat 64 (off + 8) ∧
      f.cpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)) ∧
      f.cpu.mem = store64Mem s.mem (BitVec.ofNat 64 args.out)
        (BitVec.ofNat 64 (AllZero.flag s.mem args)) ∧
      Observed m m₂ (callEvents base (s.reg 2#5) off) ∧ SystemRegistersAgree m₂ f.sail ∧
      RegistersAgree m₂ (calledState base off s) := by
  obtain ⟨m₁, m₂, ha, hj, hb₂, hs₂, _, hr, hm, _, hobs⟩ :=
    linkedCall win align leafAlign board agree hload hsite hpc
  let e := leafEnv base off m₂ s
  obtain ⟨f, rep⟩ := lantern_all_zero.replay e (calledState base off s).mem args harg
    ⟨leafMatching _ _ _ _, ready m₂ hb₂ hs₂⟩
  refine ⟨m₁, m₂, f, ha, hj, rep.walked, hb₂.of_system rep.returned.2.1, finalAgrees rep.walked,
    rep.returned.1.1.trans hr, rep.status, ?_, ?_, hobs, rep.returned.2.1, hs₂.regs⟩
  · intro r hr
    have h := rep.returned.1.2 r hr
    change f.cpu.reg (BitVec.ofNat 5 r) = (calledState base off s).reg (BitVec.ofNat 5 r) at h
    have hd : BitVec.ofNat 5 r ≠ 1#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [calledState, cpuPut_reg] at h
    by_cases hz : BitVec.ofNat 5 r = 0#5
    · rw [hz] at h ⊢
      exact h.trans (by simp [CPU.reg])
    · have hz' : BitVec.ofNat 5 r ≠ (0 : Reg) := hz
      rw [ite_eq_right hz', ite_eq_right hd] at h
      exact h
  · exact rep.memory.trans (by change store64Mem (calledState base off s).mem _ _ = _; rw [hm])

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
