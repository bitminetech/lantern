import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Finish

/-! End-to-end Sail retirement and frame result for the linked RV64 wrapper. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

inductive Retired : SailMachine → SailMachine → Nat → Prop
  | done (s) : Retired s s 0
  | next {m u v i n} (h : stepScalar.run m = .ok (some i) u) (hs : Retired u v n) :
      Retired m v (n+1)

theorem Retired.append {a b c n k} (h : Retired a b n) (t : Retired b c k) : Retired a c (n+k) := by
  induction h with
  | done => simpa using t
  | @next m u v i n hs ht ih =>
    simpa only [Nat.add_right_comm n 1 k] using Retired.next hs (ih t)

theorem RetireList.retired {m u is} (h : RetireList m u is) : Retired m u is.length := by
  induction h with
  | done => exact .done _
  | next hs _ ih => exact .next hs ih

theorem leafRetired {m f : SailMachine} {s t : CPU} {evs : List Event}
    (h : lantern_all_zero.SailWalk ramWindowPred m s f t evs) : Retired m f evs.length := by
  induction h with
  | last _ h _ _ => exact .next h (.done _)
  | step _ h _ _ _ ih => exact .next h ih

theorem ExecutedPrefix.retired {base m a frame s t n} (h : ExecutedPrefix base m a frame s t n) :
    ∃ k, k ≤ n ∧ Retired s t k := by
  induction h with
  | direct hr => exact ⟨_, le_rfl, hr.retired⟩
  | @scan s t u f sc h =>
    obtain ⟨pre, m₁, m₂, mid, ev, hr, r₁, r₂, hl, hn, r₃, _⟩ := h.path
    have h₁ : Retired pre m₂ 2 := .next r₁ (.next r₂ (.done _))
    have h₂ : Retired mid.sail t 1 := .next r₃ (.done _)
    have h₃ := ((hr.retired.append h₁).append (leafRetired hl)).append h₂
    have hlen : (stageInstructions sc).length = 5 := by cases sc <;> rfl
    exact ⟨_, by rw [hlen]; omega, h₃⟩
  | append _ _ hi hj =>
    obtain ⟨i, hi, hret₁⟩ := hi
    obtain ⟨j, hj, hret₂⟩ := hj
    exact ⟨_, Nat.add_le_add hi hj, hret₁.append hret₂⟩

def SavedRegisters (orig f : CPU) : Prop :=
  ∀ j : Fin 11, let r := savedRegister ⟨j.val, by have := j.isLt; omega⟩
    f.reg r = orig.reg r

noncomputable def executionEvents (base : Addr) (m : Memory) (a : Args) (frame : Nat) : List Event :=
  ((((entryEvents base a frame ++ coreEvents base m a frame) ++ finishEvents base a frame) ++
    restoreEvents base frame a.preset 11) ++ returnEvents base frame a.preset)

structure Completed (base : Addr) (m : Memory) (a : Args) (frame : Nat)
    (sail : SailMachine) (s : CPU) (final : SailMachine) (f : CPU) : Prop where
  path : ∃ n ≤ 3298, Retired sail final n
  observed : RunEvents base sail final (executionEvents base m a frame)
  view : StateAgrees ramWindowPred final f
  returnPC : f.pc = s.reg 1#5
  restoredSP : f.reg 2#5 = s.reg 2#5
  restoredWords : SavedRegisters s f
  stable : StableRegs s f
  success : f.reg 10#5 = 0#64
  output : u64At f.mem a.out = flag m a
  frame : ∀ q, ¬Within frame 128 q → ¬writable m a q → f.mem q = m q

theorem execute {base m a frame sm s} (he : Entry m a) (ha : FrameEntry base m a frame s)
    (h : Active base a.preset sm s) (hp : s.pc = base) :
    ∃ u f, Completed base m a frame sm s u f := by
  obtain ⟨m₁, s₁, r₁, ha₁, hf₁, hs₁, hp₁, ho₁, hq₁⟩ := enter he ha h hp
  obtain ⟨m₂, s₂, n, r₂, hn, ha₂, hf₂, hm₂, hv₂, hp₂, ho₂, hq₂⟩ := completeScans he hf₁ ha₁ hp₁
  have hsave₂ := savedOutsideScratch ha.fits hs₁ hm₂
  obtain ⟨m₃, s₃, r₃, ha₃, hp₃, hsp₃, hz₃, hsave₃, hm₃, ho₃, hq₃⟩ :=
    writeResult he ha ha₂ hf₂.sp hsave₂ hp₂ hv₂
  obtain ⟨m₄, s₄, is, r₄, hl₄, ha₄, hp₄, hm₄, hg₄, ho₄⟩ :=
    restoreFrame ha ha₃ hsp₃ hsave₃ hp₃ 11 (by decide)
  have hp₄' : s₄.pc = base+addr (atMain a.preset 0xbc) := by
    have heq : atMain a.preset 0xa6 + 2*11 = atMain a.preset 0xbc := by cases a.preset <;> decide
    rwa [heq] at hp₄
  have hra : s₄.reg 1#5 = s.reg 1#5 := by
    rw [hg₄, ite_eq_left]
    exact ⟨0, by decide, rfl⟩
  have hrsp : s₄.reg 2#5 = addr frame := by
    rw [hg₄, ite_eq_right, hsp₃]
    rintro ⟨j, _, hj⟩
    have hne : ∀ j : Fin 12, (2#5 : Reg) ≠ savedRegister j := by decide
    exact hne _ hj
  obtain ⟨u, f, r₅, ha₅, hp₅, hm₅, hs₅, hg₅, ho₅⟩ := closeAndReturn ha₄ hp₄' hrsp (by rw [hra]; exact ha.returnAligned)
  obtain ⟨nx, hnx, hx⟩ := (r₁.append r₂).retired
  have t := ((hx.append r₃.retired).append r₄.retired).append r₅.retired
  have hxBound : nx + [invert, outputPtr, outputStore, returnZero].length + is.length +
      [Lantern.RISCV64.lantern_get_builder_bid_limit.adjustFrame 8#6, retInstr].length ≤ 3298 := by
    rw [hl₄]
    change nx+4+11+2 ≤ 3298
    omega
  have hobs : RunEvents base sm u (executionEvents base m a frame) := by
    have hp₃ : ∀ x ∈ finishEvents base a frame, wrapperPC base x := by
      intro x hx
      simp only [finishEvents, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact wrapperRow h.window (by cases a.preset <;> decide) _ _ _
    have hp₄ (n : Nat) (hn : n ≤ 11) : ∀ x ∈ restoreEvents base frame a.preset n, wrapperPC base x := by
      induction n with
      | zero => intro x hx; cases hx
      | succ n ih =>
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih (by omega) x hx
        · have hh := List.mem_singleton.mp hx
          subst x
          let j : Fin 11 := ⟨n, by omega⟩
          have hz := (restoreWords a.preset j).2.2.1
          exact wrapperRow h.window (by dsimp [j] at hz; omega) _ _ _
    have hp₅ : ∀ x ∈ returnEvents base frame a.preset, wrapperPC base x := by
      intro x hx
      simp only [returnEvents, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact wrapperRow h.window (by cases a.preset <;> decide) _ _ _
    exact (((ho₁.append ho₂).append (.direct ho₃ hp₃)).append (.direct ho₄ (hp₄ 11 (by decide)))).append
      (.direct ho₅ hp₅)
  refine ⟨u, f, ⟨⟨_, hxBound, t⟩, hobs, ha₅.view, hp₅.trans hra, hs₅.trans ha.sp.symm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    let j' : Fin 12 := ⟨j.val, by have := j.isLt; omega⟩
    change f.reg (savedRegister j') = s.reg _
    have hne : ∀ k : Fin 12, savedRegister k ≠ 2#5 := by decide
    rw [hg₅ _ (hne j'), hg₄, ite_eq_left]
    exact ⟨j, j.isLt, rfl⟩
  · have hq₄ : StableRegs s₃ s₄ := by
      intro r hr
      rw [hg₄, ite_eq_right]
      rintro ⟨j, _, h⟩
      have hn : ∀ k : Fin 12, savedRegister k ∉ unchangedLP64D := by decide
      rw [h] at hr
      exact hn _ hr
    have hq₅ : StableRegs s₄ f := fun r hr => hg₅ r (stableNot hr (by decide))
    exact ((((hq₁.trans hq₂).trans hq₃).trans hq₄).trans hq₅)
  · rw [hg₅ _ (by decide), hg₄, ite_eq_right, hz₃]
    rintro ⟨j, _, hj⟩
    have hne : ∀ k : Fin 12, (10#5 : Reg) ≠ savedRegister k := by decide
    exact hne _ hj
  · rw [hm₅, hm₄, hm₃, u64At_store64Mem _ _ _ he.outFits, BitVec.toNat_ofNat]
    unfold flag
    split <;> decide
  · intro q hq hw
    rw [hm₅, hm₄, hm₃, store64Mem_outside _ _ _ he.outFits _ hw, hf₂.fixed _ hq]

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
