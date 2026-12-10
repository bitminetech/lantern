import LanternReference.CompressedLen
import LanternModels.ARM64.lantern_compressed_lenImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compressed_len` on ARM64 (`Armv8.0-A`, AAPCS64),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_compressed_len

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compressed_len
open Lantern.Reference
open Lantern.Reference.CompressedLen
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev Args := Lantern.Reference.CompressedLen.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

def fixEnv (e : Contract.Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = fun i s =>
    { pc := s.pc
      low := s.sp
      accesses := dataAccesses i s
      target := if isCall i then some s.pc else none }

def machine : Lantern.Contract.Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a :=
    fixEnv e ∧
    Contract.Admissible [a.toNat] (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := Contract.stack
  exec := Contract.Exec
  returned e f :=
    Contract.Returned e f ∧
    f.pstate.c = decide (2 ^ 64 ≤ boundNat (e.state.readReg64 (argReg 0)).toNat)
  samePublic := Contract.SamePublic

private theorem decode_word0 : Arm64.decode words0[0] =
    some (.moveWide .W64 .MOVZ (.gpr 9#5) 6#16 0) := by decide
private theorem decode_word1 : Arm64.decode words0[1] =
    some (.dataProc2 .W64 .UDIV (.gpr 9#5) (.gpr 0#5) (.gpr 9#5)) := by decide
private theorem decode_word2 : Arm64.decode words0[2] =
    some (.addSubImm .W64 .ADDS (.gpr 0#5) (.gpr 0#5) 32#12 false) := by decide
private theorem decode_word3 : Arm64.decode words0[3] =
    some (.bCond .CS 8#64) := by decide
private theorem decode_word4 : Arm64.decode words0[4] =
    some (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0) := by decide
private theorem decode_word5 : Arm64.decode words0[5] =
    some (.ret (.gpr 30#5)) := by decide

private def i0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 6#16 0
private def i1 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 9#5) (.gpr 0#5) (.gpr 9#5)
private def i2 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 0#5) (.gpr 0#5) 32#12 false
private def i3 : Arm64.Instr := .bCond .CS 8#64
private def i4 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
private def i5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 9#5) = 6#64 ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 9#5) ((6#16 : BitVec 16).zeroExtend 64 <<< 0)).readReg64 (.gpr 9#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]; decide
  · intro k hk
    change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State)
    (hx9 : s.readReg64 (.gpr 9#5) = 6#64) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((s.readReg64 (.gpr 0#5)).toNat / 6) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 9#5)
      (if s.readReg64 (.gpr 9#5) == 0#64 then 0#64
        else s.readReg64 (.gpr 0#5) / s.readReg64 (.gpr 9#5))).readReg64 (.gpr 9#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), hx9]
    have hne : (6#64 == 0#64) = false := rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    have hmod : (6 % 2 ^ 64 : Nat) = 6 := rfl
    rw [hmod]
    have hlt : (s.readReg64 (.gpr 0#5)).toNat / 6 < 2 ^ 64 := by
      have := (s.readReg64 (.gpr 0#5)).isLt; omega
    exact (Nat.mod_eq_of_lt hlt).symm
  · intro k hk
    change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 32#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 0#5)).toNat + 32) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 0#5)
      (AddWithCarry64 (s.readReg64 (.gpr 0#5)) ((32#12 : BitVec 12).zeroExtend 64) false).1).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]; rfl
  · change (AddWithCarry64 (s.readReg64 (.gpr 0#5)) ((32#12 : BitVec 12).zeroExtend 64) false).2.c = _
    rw [addWithCarry64_false_c]; rfl
  · intro k hk
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3_taken (prog : Arm64.Program) (s : Arm64.State) (hc : s.pstate.c = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 8#64 ∧ s'.pstate.c = true ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i3 s = { s with pc := s.pc + 8#64 } := by
    change (if s.pstate.c then { s with pc := s.pc + 8#64 } else s.advancePC) = _
    simp [hc]
  rw [heq]; exact ⟨rfl, hc, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i3_fall (prog : Arm64.Program) (s : Arm64.State) (hc : s.pstate.c = false) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i3 s = s.advancePC := by
    change (if s.pstate.c then { s with pc := s.pc + 8#64 } else s.advancePC) = _
    simp [hc]
  rw [heq]; exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 9#5) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 0#5)).toNat + (s.readReg64 (.gpr 9#5)).toNat) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 0#5)
      (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (shift64 (s.readReg64 (.gpr 9#5)) .LSL 0) false).1).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
    simp [shift64]
  · change (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (shift64 (s.readReg64 (.gpr 9#5)) .LSL 0) false).2.c = _
    rw [addWithCarry64_false_c]
    simp [shift64]
  · intro k hk
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    s'.pstate.c = s.pstate.c ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem eval_compressed_len (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible [a.toNat] (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Contract.project e f evs =
        { status := (f.readReg64 (argReg 0)).toNat
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      evs.length = (if 2 ^ 64 ≤ a.toNat + 32 then 5 else 6) ∧
      (∀ p, f.mem.read8 p = m p) ∧
      (boundNat a.toNat < 2 ^ 64 → (f.readReg64 (argReg 0)).toNat = boundNat a.toNat) ∧
      (2 ^ 64 ≤ boundNat a.toNat → (f.readReg64 (argReg 0)).toNat < 2 ^ 64) ∧
      Contract.Returned e f ∧
      f.pstate.c = decide (2 ^ 64 ≤ boundNat (e.state.readReg64 (argReg 0)).toNat) := by
  rcases hfix with ⟨hprog, _htext, hentry, hmk⟩
  have hload := hadm.loaded
  rw [hprog] at hload
  have hmem0 := hadm.memory
  have hrun0 := hadm.running
  have hpc0 := hadm.pc
  have hpc0' : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by simpa [hentry] using hpc0
  have f0 : e.prog.fetchMem e.state.mem (e.base + BitVec.ofNat 64 (4 * 0)) = some i0 := by
    rw [hprog, fetch_word_at e.base words0 e.state.mem hload ⟨0, by decide⟩, decode_word0]; rfl
  have f1 : e.prog.fetchMem e.state.mem (e.base + BitVec.ofNat 64 (4 * 1)) = some i1 := by
    rw [hprog, fetch_word_at e.base words0 e.state.mem hload ⟨1, by decide⟩, decode_word1]; rfl
  have f2 : e.prog.fetchMem e.state.mem (e.base + BitVec.ofNat 64 (4 * 2)) = some i2 := by
    rw [hprog, fetch_word_at e.base words0 e.state.mem hload ⟨2, by decide⟩, decode_word2]; rfl
  have f3 : e.prog.fetchMem e.state.mem (e.base + BitVec.ofNat 64 (4 * 3)) = some i3 := by
    rw [hprog, fetch_word_at e.base words0 e.state.mem hload ⟨3, by decide⟩, decode_word3]; rfl
  have f4 : e.prog.fetchMem e.state.mem (e.base + BitVec.ofNat 64 (4 * 4)) = some i4 := by
    rw [hprog, fetch_word_at e.base words0 e.state.mem hload ⟨4, by decide⟩, decode_word4]; rfl
  have f5 : e.prog.fetchMem e.state.mem (e.base + BitVec.ofNat 64 (4 * 5)) = some i5 := by
    rw [hprog, fetch_word_at e.base words0 e.state.mem hload ⟨5, by decide⟩, decode_word5]; rfl
  obtain ⟨s0, hs0_eq⟩ : ∃ s0, s0 = e.state := ⟨_, rfl⟩
  have hs0_pc : s0.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hs0_eq]; exact hpc0'
  have hs0_run : s0.status = .Running := by rw [hs0_eq]; exact hrun0
  have hx0_s0 : s0.readReg64 (.gpr 0#5) = a.toBitVec := by
    have hx0 := hadm.argRegs 0 (by simp)
    rw [hs0_eq]; simpa [argReg] using hx0
  have ha_nat : a.toBitVec.toNat = a.toNat := by simp
  -- i0: mov x9, #6
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_pc0, hs1_x9, hs1_keep, hs1_mem, hs1_sp, hs1_run⟩ := step_i0 e.prog s0
  rw [← hs1_eq] at hs1_pc0 hs1_x9 hs1_keep hs1_mem hs1_sp hs1_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hs0_pc]; bv_omega
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = a.toBitVec := by
    rw [hs1_keep 0#5 (by decide), hx0_s0]
  rw [hs0_run] at hs1_run
  -- i1: udiv x9, x0, x9
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_pc0, hs2_x9_0, hs2_keep, hs2_mem, hs2_sp, hs2_run⟩ := step_i1 e.prog s1 hs1_x9
  rw [← hs2_eq] at hs2_pc0 hs2_x9_0 hs2_keep hs2_mem hs2_sp hs2_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc]; bv_omega
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = a.toBitVec := by
    rw [hs2_keep 0#5 (by decide), hs1_x0]
  have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs2_x9_0, hs1_x0, ha_nat]
  rw [hs1_run] at hs2_run
  -- i2: adds x0, x0, #32
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_pc0, hs3_x0_0, hs3_c, hs3_keep, hs3_mem, hs3_sp, hs3_run⟩ := step_i2 e.prog s2
  rw [← hs3_eq] at hs3_pc0 hs3_x0_0 hs3_c hs3_keep hs3_mem hs3_sp hs3_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc]; bv_omega
  rw [hs2_x0] at hs3_x0_0 hs3_c
  rw [ha_nat] at hs3_c
  have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs3_keep 9#5 (by decide), hs2_x9]
  rw [hs2_run] at hs3_run
  have hs3_keep_all : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 9#5 →
      s3.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk0 hk9
    rw [hs3_keep k hk0, hs2_keep k hk9, hs1_keep k hk9]
  -- i3: b.cs #8
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 32
  · have hc_true : s3.pstate.c = true := by simp [hs3_c, hov1]
    obtain ⟨hs4_pc0, hs4_c, hs4_keep, hs4_mem, hs4_sp, hs4_run⟩ := step_i3_taken e.prog s3 hc_true
    rw [← hs4_eq] at hs4_pc0 hs4_c hs4_keep hs4_mem hs4_sp hs4_run
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs4_pc0, hs3_pc]; bv_omega
    rw [hs3_run] at hs4_run
    obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i5 s4 := ⟨_, rfl⟩
    obtain ⟨hf_pc0, hf_c, hf_keep, hf_mem, hf_sp, hf_run⟩ := step_i5 e.prog s4
    rw [← hf_eq] at hf_pc0 hf_c hf_keep hf_mem hf_sp hf_run
    rw [hs4_run] at hf_run
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i5 s4] := by
      rw [← hs0_eq]
      refine .step hs0_run (by rw [hs0_pc, hs0_eq]; exact f0) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs1_eq]
      refine .step hs1_run (by rw [hs1_pc, hs1_mem, hs0_eq]; exact f1) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs2_eq]
      refine .step hs2_run (by rw [hs2_pc, hs2_mem, hs1_mem, hs0_eq]; exact f2) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs3_eq]
      refine .step hs3_run (by rw [hs3_pc, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f3) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs4_eq, hf_eq]
      exact .last hs4_run (by rw [hs4_pc, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f5)
        rfl (by rw [← hf_eq]; exact hf_run)
    have hmem_f : f.mem = e.state.mem := by
      rw [hf_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
    have hproj : Contract.project e f
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i5 s4] =
        { status := (f.readReg64 (argReg 0)).toNat
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := 5 } := by
      unfold Contract.project
      let evs5 := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i5 s4]
      have hreads : Contract.dataBytes e false evs5 = [] :=
        dataBytes_eq_nil_of_all e false evs5 (fun ev hev => by
          simp only [evs5, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl <;> (rw [hmk]; rfl))
      have hwrites : Contract.dataBytes e true evs5 = [] :=
        dataBytes_eq_nil_of_all e true evs5 (fun ev hev => by
          simp only [evs5, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl <;> (rw [hmk]; rfl))
      have hcalls : Contract.calls e evs5 = [] :=
        calls_eq_nil_of_all e evs5 (fun ev hev => by
          simp only [evs5, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl <;> (rw [hmk]; rfl))
      have hstack : Contract.stackUse e evs5 = 0 :=
        stackUse_eq_zero_of_sp e evs5 (fun ev hev => by
          dsimp only [evs5] at hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl
          · rw [hmk]; exact hs0_eq ▸ rfl
          · rw [hmk]; dsimp only; rw [hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs2_sp, hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs3_sp, hs2_sp, hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs4_sp, hs3_sp, hs2_sp, hs1_sp, hs0_eq])
      dsimp only [evs5] at hreads hwrites hcalls hstack
      simp only [hmem_f, funext hmem0, hreads, hwrites, hcalls, hstack, List.length_cons, List.length_nil]
    have hbound_ge : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    refine ⟨f, _, hwalk, hproj, by simp [hov1], fun p => by rw [hmem_f, hmem0], ?_, ?_, ?_, ?_⟩
    · intro hlt; omega
    · intro _; exact (f.readReg64 (argReg 0)).isLt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc0, hs4_keep 30#5, hs3_keep_all 30#5 (by decide) (by decide), hs0_eq]; rfl
      · rw [hf_sp, hs4_sp, hs3_sp, hs2_sp, hs1_sp, hs0_eq]
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hf_keep _, hs4_keep _, hs3_keep_all _ hk0 hk9, hs0_eq]
      · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
        rw [hf_keep 18#5, hs4_keep 18#5, hs3_keep_all 18#5 (by decide) (by decide), hs0_eq]
    · rw [hf_c, hs4_c, ← hs0_eq]; change _ = decide (2 ^ 64 ≤ boundNat (s0.readReg64 (.gpr 0#5)).toNat); rw [hx0_s0, ha_nat]
      exact (decide_eq_true hbound_ge).symm
  · have hc_false : s3.pstate.c = false := by simp [hs3_c, hov1]
    have hlt1 : a.toNat + 32 < 2 ^ 64 := by omega
    obtain ⟨hs4_pc0, hs4_keep, hs4_mem, hs4_sp, hs4_run⟩ := step_i3_fall e.prog s3 hc_false
    rw [← hs4_eq] at hs4_pc0 hs4_keep hs4_mem hs4_sp hs4_run
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, hs3_pc]; bv_omega
    rw [hs3_run] at hs4_run
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    obtain ⟨hs5_pc0, hs5_x0_0, hs5_c0, hs5_keep, hs5_mem, hs5_sp, hs5_run⟩ := step_i4 e.prog s4
    rw [← hs5_eq] at hs5_pc0 hs5_x0_0 hs5_c0 hs5_keep hs5_mem hs5_sp hs5_run
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc]; bv_omega
    rw [hs4_run] at hs5_run
    obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    obtain ⟨hf_pc0, hf_c, hf_keep, hf_mem, hf_sp, hf_run⟩ := step_i5 e.prog s5
    rw [← hf_eq] at hf_pc0 hf_c hf_keep hf_mem hf_sp hf_run
    rw [hs5_run] at hf_run
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = a.toBitVec + 32#64 := by
      rw [hs4_keep 0#5, hs3_x0_0]
    have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.toNat / 6) := by
      rw [hs4_keep 9#5, hs3_x9]
    have hs4_x0_nat : (s4.readReg64 (.gpr 0#5)).toNat = a.toNat + 32 := by
      rw [hs4_x0, BitVec.toNat_add, ha_nat]
      change (a.toNat + 32) % 2 ^ 64 = a.toNat + 32
      exact Nat.mod_eq_of_lt hlt1
    have hs4_x9_nat : (s4.readReg64 (.gpr 9#5)).toNat = a.toNat / 6 := by
      rw [hs4_x9, BitVec.toNat_ofNat]
      have : a.toNat / 6 < 2 ^ 64 := by have := a.toBitVec.isLt; omega
      exact Nat.mod_eq_of_lt this
    have hf_x0_nat : (f.readReg64 (argReg 0)).toNat = boundNat a.toNat % 2 ^ 64 := by
      change (f.readReg64 (.gpr 0#5)).toNat = _
      rw [hf_keep 0#5, hs5_x0_0, BitVec.toNat_add, hs4_x0_nat, hs4_x9_nat]
      unfold boundNat; congr 1; omega
    have hf_c_eq : f.pstate.c = decide (2 ^ 64 ≤ boundNat a.toNat) := by
      rw [hf_c, hs5_c0, hs4_x0_nat, hs4_x9_nat]
      unfold boundNat; congr 1; apply propext; omega
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i5 s5] := by
      rw [← hs0_eq]
      refine .step hs0_run (by rw [hs0_pc, hs0_eq]; exact f0) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs1_eq]
      refine .step hs1_run (by rw [hs1_pc, hs1_mem, hs0_eq]; exact f1) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs2_eq]
      refine .step hs2_run (by rw [hs2_pc, hs2_mem, hs1_mem, hs0_eq]; exact f2) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs3_eq]
      refine .step hs3_run (by rw [hs3_pc, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f3) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs4_eq]
      refine .step hs4_run (by rw [hs4_pc, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f4) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs5_eq, hf_eq]
      exact .last hs5_run (by rw [hs5_pc, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f5)
        rfl (by rw [← hf_eq]; exact hf_run)
    have hmem_f : f.mem = e.state.mem := by
      rw [hf_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
    have hproj : Contract.project e f
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i5 s5] =
        { status := (f.readReg64 (argReg 0)).toNat
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := 6 } := by
      unfold Contract.project
      let evs6 := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
      have hreads : Contract.dataBytes e false evs6 = [] :=
        dataBytes_eq_nil_of_all e false evs6 (fun ev hev => by
          simp only [evs6, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmk]; rfl))
      have hwrites : Contract.dataBytes e true evs6 = [] :=
        dataBytes_eq_nil_of_all e true evs6 (fun ev hev => by
          simp only [evs6, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmk]; rfl))
      have hcalls : Contract.calls e evs6 = [] :=
        calls_eq_nil_of_all e evs6 (fun ev hev => by
          simp only [evs6, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmk]; rfl))
      have hstack : Contract.stackUse e evs6 = 0 :=
        stackUse_eq_zero_of_sp e evs6 (fun ev hev => by
          dsimp only [evs6] at hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hmk]; exact hs0_eq ▸ rfl
          · rw [hmk]; dsimp only; rw [hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs2_sp, hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs3_sp, hs2_sp, hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs4_sp, hs3_sp, hs2_sp, hs1_sp, hs0_eq]
          · rw [hmk]; dsimp only; rw [hs5_sp, hs4_sp, hs3_sp, hs2_sp, hs1_sp, hs0_eq])
      dsimp only [evs6] at hreads hwrites hcalls hstack
      simp only [hmem_f, funext hmem0, hreads, hwrites, hcalls, hstack, List.length_cons, List.length_nil]
    refine ⟨f, _, hwalk, hproj, by simp [hov1], fun p => by rw [hmem_f, hmem0], ?_, ?_, ?_, ?_⟩
    · intro hlt; rw [hf_x0_nat, Nat.mod_eq_of_lt hlt]
    · intro _; exact (f.readReg64 (argReg 0)).isLt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc0, hs5_keep 30#5 (by decide), hs4_keep 30#5,
          hs3_keep_all 30#5 (by decide) (by decide), hs0_eq]; rfl
      · rw [hf_sp, hs5_sp, hs4_sp, hs3_sp, hs2_sp, hs1_sp, hs0_eq]
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hf_keep _, hs5_keep _ hk0, hs4_keep _, hs3_keep_all _ hk0 hk9, hs0_eq]
      · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
        rw [hf_keep 18#5, hs5_keep 18#5 (by decide), hs4_keep 18#5,
          hs3_keep_all 18#5 (by decide) (by decide), hs0_eq]
    · rw [hf_c_eq, ← hs0_eq]; change _ = decide (2 ^ 64 ≤ boundNat (s0.readReg64 (.gpr 0#5)).toNat); rw [hx0_s0, ha_nat]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hproj, hlen, _hmem, hlt, hge, hret, hc⟩ :=
    eval_compressed_len e m a hfix hadm
  have hsteps : evs.length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound; split <;> omega
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  refine ⟨?_, ⟨hret, hc⟩⟩
  refine
    { result := ⟨fun _ => rfl, hlt, hge⟩
      writes := fun p hp => by simp at hp
      reads := fun p hp => by simp at hp
      unchanged := fun _ _ _ _ => rfl
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc' => by simp at hc'
      stack := Nat.zero_le _
      steps := hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ _ _ ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ _ _ hex1 hex2
  obtain ⟨f1', evs1, hwalk1, hproj1, hlen1, _, _, _, _, _⟩ := eval_compressed_len e₁ m₁ a hfix1 hadm1
  obtain ⟨f2', evs2, hwalk2, hproj2, hlen2, _, _, _, _, _⟩ := eval_compressed_len e₂ m₂ a hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
  rw [hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, hlen1.trans hlen2.symm⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := (0 : UInt64)
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem := mkCodeMem base prog
  let s : Arm64.State :=
    { sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := bytes0.size
      calleeName := fun _ => ""
      mkEvent := fun i st =>
        { pc := st.pc, low := st.sp, accesses := dataAccesses i st,
          target := if isCall i then some st.pc else none }
      stackBytes := 0
      entryOffset := 0 }
  refine ⟨e, fun p => mem.read8 p, a, trivial, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hlen : ([a.toNat] : List Nat).length = 1 := rfl
        have : i = 0 := by omega
        subst this
        rfl
      argFit := fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      dataApart := fun _ h => False.elim h
      stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.Proofs.ARM64.lantern_compressed_len

namespace Lantern.ARM64.lantern_compressed_len

abbrev machine : Lantern.Contract.Machine Lantern.Reference.CompressedLen.Args :=
  Lantern.Proofs.ARM64.lantern_compressed_len.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.CompressedLen.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compressed_len.stepBound

theorem equal : Lantern.Reference.CompressedLen.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compressed_len.equal

theorem publicTrace : Lantern.Reference.CompressedLen.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compressed_len.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.CompressedLen.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compressed_len.nonVacuity

end Lantern.ARM64.lantern_compressed_len
