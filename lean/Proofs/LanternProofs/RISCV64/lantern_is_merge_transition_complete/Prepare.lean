import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Stage
import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Observation

/-! Project the exact two ADDIs, stack store, and compressed pointer setup to Sail. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.RISCV64.lantern_get_builder_bid_limit (cpuStep retireSaveSlot retireLoadSlot)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

inductive RetireList : SailMachine → SailMachine → List instruction → Prop
  | done (m) : RetireList m m []
  | next {m u v xs i} (h : stepScalar.run m = .ok (some i) u)
      (tail : RetireList u v xs) : RetireList m v (i :: xs)

theorem RetireList.append {s u v xs ys} (h : RetireList s u xs) (t : RetireList u v ys) :
    RetireList s v (xs ++ ys) := by
  induction h with
  | done => exact t
  | next hs _ ih => exact .next hs (ih t)

theorem stackPtrAt {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (win : RAMWindow base ((linkedBytes p).size + 2)) (align : base.toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (loaded : wrapperLoaded p base s)
    (off : Nat) (hoff : off + 2 ≤ (linkedBytes p).size) (heven : off % 2 = 0)
    (hpc : s.pc = base + addr off) (word : BitVec 16) (hword : halfAt p off = word)
    (hc : isRVC word = true) (r : BitVec 3) (v : BitVec 8)
    (hh : (r = 3#3 ∧ v = 2#8) ∨ (r = 4#3 ∧ v = 4#8))
    (hd : (ext_decode_compressed word).run m = .ok (stackPtr r v) m) :
    ∃ u, stepScalar.run m = .ok (some (stackPtr r v)) u ∧ ScalarBoard u ∧
      StateAgrees ramWindowPred u (cpuStep s (stackPtr r v)) ∧ SystemRegistersAgree m u := by
  let dst := r.zeroExtend 5 + 8#5
  let imm := 0#2 +++ (v +++ 0#2)
  let i := addi imm 2#5 dst
  let next := setNextPC m (cpuAdvance s 2).pc
  have hx : (executeSupported (stackPtr r v)).run next = .ok (.ExecuteAs i) next := by
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have he := exec_ITYPE next s (agree.regs.next _) imm 2#5 dst .ADDI
  obtain ⟨u, hret, hb, ha, hs⟩ := lantern_can_builder_cover_bid.retireExpandedGpr m s agree board 2 (stackPtr r v) i dst
    (s.reg 2#5 + imm.signExtend 64) hx he
  have hval : imm.signExtend 64 = (v +++ 0#2).zeroExtend 64 := by
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨u, step16At win align board agree loaded off hoff heven hpc word _ hword hc hd hret, hb, ?_, hs⟩
  simpa only [cpuStep, hval, dst] using ha

def stageInstructions (sc : Scan) : List instruction :=
  [addi (BitVec.ofNat 12 sc.offset) 9#5 10#5, addi (BitVec.ofNat 12 sc.length) 0#5 11#5,
   stackStore 1#6 11#5, stackPtr 3#3 2#8, stackPtr 4#3 4#8]

def afterSpan (sc : Scan) (s : CPU) : CPU :=
  cpuPut (cpuAdvance s 4) 10#5 (s.reg 9#5 + (BitVec.ofNat 12 sc.offset).signExtend 64)

def afterLength (sc : Scan) (s : CPU) : CPU :=
  cpuPut (cpuAdvance s 4) 11#5 (s.reg 0#5 + (BitVec.ofNat 12 sc.length).signExtend 64)

def afterStage (sc : Scan) (s : CPU) : CPU :=
  cpuStep (cpuStep (cpuStep (afterLength sc (afterSpan sc s)) (stackStore 1#6 11#5))
    (stackPtr 3#3 2#8)) (stackPtr 4#3 4#8)

theorem pcAdvance (pc : Addr) (off step : Nat) : (pc + addr off) + addr step = pc + addr (off+step) := by
  rw [BitVec.add_assoc]
  exact congrArg (pc + ·) (BitVec.ofNat_add off step).symm

def stagingEvents (base sp : Addr) (p : Preset) (sc : Scan) : List Event :=
  let off := stageAt p sc
  [row base sp off, row base sp (off+4),
    row base sp (off+8) [⟨true, sp+8#64, 8⟩], row base sp (off+10), row base sp (off+12)]

theorem stageInstructionsRun {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (win : RAMWindow base ((linkedBytes p).size + 2)) (align : base.toNat % 2 = 0)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (loaded : wrapperLoaded p base s)
    (sc : Scan) (hpc : s.pc = base + addr (stageAt p sc))
    (hw : RAMWindow (s.reg 2#5 + 8#64) 8) (hal : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (hSafe : ∀ v, wrapperLoaded p base {s with mem := store64Mem s.mem (s.reg 2#5 + 8#64) v}) :
    ∃ u, RetireList m u (stageInstructions sc) ∧ Observed m u (stagingEvents base (s.reg 2#5) p sc) ∧ ScalarBoard u ∧
      StateAgrees ramWindowPred u (afterStage sc s) ∧ wrapperLoaded p base (afterStage sc s) ∧
      (afterStage sc s).pc = base + addr (linkAt p sc) := by
  let o := stageAt p sc
  let s₁ := afterSpan sc s
  let s₂ := afterLength sc s₁
  let s₃ := cpuStep s₂ (stackStore 1#6 11#5)
  let s₄ := cpuStep s₃ (stackPtr 3#3 2#8)
  let s₅ := cpuStep s₄ (stackPtr 4#3 4#8)
  obtain ⟨he, hSize, w₀, w₁, w₂, w₃, w₄, _⟩ := stageWords p sc
  have hWin : RAMWindow base (linkedBytes p).size := ⟨win.1, by have := win.2; omega⟩
  have hz₀ : isRVC (halfAt p o) = false := by cases p <;> cases sc <;> decide
  have hz₁ : isRVC (halfAt p (o+4)) = false := by cases p <;> cases sc <;> decide
  obtain ⟨m₁, h₁, b₁, a₁, sy₁⟩ := addiAt hWin align board agree loaded o (by omega) he
    hpc (spanWord sc) w₀ hz₀ _ _ _ (decodeSpan m board sc)
  have p₁ : s₁.pc = base + addr (o+4) := by
    change s.pc + addr 4 = _
    rw [hpc, pcAdvance]
  have l₁ : wrapperLoaded p base s₁ := loaded
  obtain ⟨m₂, h₂, b₂, a₂, sy₂⟩ := addiAt hWin align b₁ (show StateAgrees ramWindowPred m₁ s₁ from a₁)
    l₁ (o+4) (by omega) (by omega) p₁ (lengthWord sc) w₁ hz₁ _ _ _ (decodeLength m₁ b₁ sc)
  have hsp : s₂.reg 2#5 = s.reg 2#5 := by
    simp [s₂, s₁, afterLength, afterSpan, cpuPut_reg, cpuAdvance_reg]
  have p₂ : s₂.pc = base + addr (o+8) := by
    change s₁.pc + addr 4 = _
    rw [p₁, pcAdvance]
  have l₂ : wrapperLoaded p base s₂ := loaded
  have hw₂ : RAMWindow (s₂.reg 2#5 + (1#6 +++ 0#3).zeroExtend 64) 8 := by rw [hsp]; exact hw
  have hal₂ : (s₂.reg 2#5 + (1#6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by rw [hsp]; exact hal
  obtain ⟨m₃, r₃, b₃, a₃, sy₃⟩ := retireSaveSlot m₂ s₂ b₂ a₂ 1#6 11#5 hw₂ hal₂
  have h₃ := step16At win align b₂ a₂ l₂ (o+8) (by omega) (by omega) p₂ 0xe42e#16 _ w₂
    (by decide) (decodeStackStore m₂ b₂) r₃
  have p₃ : s₃.pc = base + addr (o+10) := by
    change s₂.pc + addr 2 = _
    rw [p₂, pcAdvance]
  have l₃ : wrapperLoaded p base s₃ := by
    change ∀ i hi, store64Mem s.mem (s₂.reg 2#5+8#64) (s₂.reg 11#5) (base + addr i) = _
    rw [hsp]
    exact hSafe _
  obtain ⟨m₄, h₄, b₄, a₄, sy₄⟩ := stackPtrAt win align b₃ (show StateAgrees ramWindowPred m₃ s₃ from a₃)
    l₃ (o+10) (by omega) (by omega) p₃ 0x002c#16 w₃ (by decide) _ _ (Or.inl ⟨rfl, rfl⟩) (decodeCountPtr m₃ b₃)
  have p₄ : s₄.pc = base + addr (o+12) := by
    change s₃.pc + addr 2 = _
    rw [p₃, pcAdvance]
  have l₄ : wrapperLoaded p base s₄ := l₃
  obtain ⟨m₅, h₅, b₅, a₅, sy₅⟩ := stackPtrAt win align b₄ (show StateAgrees ramWindowPred m₄ s₄ from a₄)
    l₄ (o+12) (by omega) (by omega) p₄ 0x0810#16 w₄ (by decide) _ _ (Or.inr ⟨rfl, rfl⟩) (decodeFlagPtr m₄ b₄)
  refine ⟨m₅, .next h₁ (.next h₂ (.next h₃ (.next h₄ (.next h₅ (.done _))))), ?_, b₅, a₅, l₄, ?_⟩
  · have sp₁ : s₁.reg 2#5 = s.reg 2#5 := by simp [s₁, afterSpan, cpuPut_reg, cpuAdvance_reg]
    have sp₃ : s₃.reg 2#5 = s.reg 2#5 := hsp
    have sp₄ : s₄.reg 2#5 = s.reg 2#5 := by
      simp only [s₄, stackPtr, cpuStep, cpuPut_reg, cpuAdvance_reg]
      exact sp₃
    exact .nextAt h₁ sy₁ agree.regs (by simp [cpuObservation, instructionAccesses, instructionCall, row, addi, hpc])
      (.nextAt (s := s₁) h₂ sy₂ a₁.regs (by simp [cpuObservation, instructionAccesses, instructionCall, row, addi, p₁, sp₁, o])
      (.nextAt (s := s₂) h₃ sy₃ a₂.regs (by simp [cpuObservation, instructionAccesses, instructionCall, row, stackStore, p₂, hsp, o])
      (.nextAt (s := s₃) h₄ sy₄ a₃.regs (by simp [cpuObservation, instructionAccesses, instructionCall, row, stackPtr, p₃, sp₃, o])
      (.nextAt (s := s₄) h₅ sy₅ a₄.regs (by simp [cpuObservation, instructionAccesses, instructionCall, row, stackPtr, p₄, sp₄, o]) (.done _)))))
  · change s₄.pc + addr 2 = base + addr (o+14)
    rw [p₄, pcAdvance]

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
