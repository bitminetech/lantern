import LanternReference.ChunkBound
import LanternModels.ARM64.lantern_chunk_boundImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_chunk_bound` on ARM64 (`Armv8.0-A`, AAPCS64),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_chunk_bound

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_chunk_bound
open Lantern.Reference
open Lantern.Reference.ChunkBound
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev Args := Lantern.Reference.ChunkBound.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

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
    some (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 0#5) 16 63) := by decide
private theorem decode_word1 : Arm64.decode words0[1] =
    some (.logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0xffff#64) := by decide
private theorem decode_word2 : Arm64.decode words0[2] =
    some (.condSelect .W64 .CSINC (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .EQ) := by decide
private theorem decode_word3 : Arm64.decode words0[3] =
    some (.addSubImm .W64 .ADDS (.gpr 0#5) (.gpr 0#5) 25#12 false) := by decide
private theorem decode_word4 : Arm64.decode words0[4] =
    some (.bCond .CS 8#64) := by decide
private theorem decode_word5 : Arm64.decode words0[5] =
    some (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 3) := by decide
private theorem decode_word6 : Arm64.decode words0[6] =
    some (.ret (.gpr 30#5)) := by decide

private theorem ceil_bitvec_eq (x : BitVec 64) :
    ((x >>> 16) + if (x &&& 0xffff#64) == 0#64 then 0#64 else 1#64).toNat =
      (x.toNat + 65535) / 65536 := by
  have h1 : (x >>> 16).toNat = x.toNat / 65536 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (x &&& 0xffff#64).toNat = x.toNat % 65536 := by
    rw [BitVec.toNat_and]
    change x.toNat &&& (2 ^ 16 - 1) = x.toNat % 65536
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hceil := ceil65536_eq x.toNat
  by_cases hz : x.toNat % 65536 = 0
  · have hbe : ((x &&& 0xffff#64) == 0#64) = true := by
      rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [h2, hz]
    rw [hbe]
    simp only [↓reduceIte, BitVec.add_zero, h1, hceil, hz, Nat.add_zero]
  · have hbe : ((x &&& 0xffff#64) == 0#64) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [h2] at this
      exact hz this
    rw [hbe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : x.toNat / 65536 < 2 ^ 48 := by
      have := x.isLt
      omega
    have hsum : (x >>> 16).toNat + (1#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [h1]; change x.toNat / 65536 + 1 < 2 ^ 64; omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum, h1, hceil]
    simp [hz]

private def i0 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 0#5) 16 63
private def i1 : Arm64.Instr := .logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0xffff#64
private def i2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .EQ
private def i3 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 0#5) (.gpr 0#5) 25#12 false
private def i4 : Arm64.Instr := .bCond .CS 8#64
private def i5 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 3
private def i6 : Arm64.Instr := .ret (.gpr 30#5)

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 0#5) >>> 16 ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 9#5) (s.readReg64 (.gpr 0#5) >>> 16)).readReg64 (.gpr 9#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  · intro k hk
    change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧
    s'.pstate.z = ((s.readReg64 (.gpr 0#5) &&& 0xffff#64) == 0#64) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro k; rfl

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 9#5) =
      (if s.pstate.z then s.readReg64 (.gpr 9#5) else s.readReg64 (.gpr 9#5) + 1#64) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  · intro k hk
    change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 25#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 0#5)).toNat + 25) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 0#5) (AddWithCarry64 (s.readReg64 (.gpr 0#5)) 25#64 false).1).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr 0#5)) 25#64 false).2.c = _
    rw [addWithCarry64_false_c]; rfl
  · intro k hk
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i4_taken (prog : Arm64.Program) (s : Arm64.State) (hc : s.pstate.c = true) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 8#64 ∧ s'.pstate.c = true ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i4 s = { s with pc := s.pc + 8#64 } := by
    change (if s.pstate.c then { s with pc := s.pc + 8#64 } else s.advancePC) = _
    simp [hc]
  rw [heq]; exact ⟨rfl, hc, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i4_fall (prog : Arm64.Program) (s : Arm64.State) (hc : s.pstate.c = false) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heq : prog.evalInst i4 s = s.advancePC := by
    change (if s.pstate.c then { s with pc := s.pc + 8#64 } else s.advancePC) = _
    simp [hc]
  rw [heq]; exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + (s.readReg64 (.gpr 9#5) <<< 3) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 0#5)).toNat + (s.readReg64 (.gpr 9#5) <<< 3).toNat) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 0#5)
      (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 9#5) <<< 3) false).1).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 9#5) <<< 3) false).2.c = _
    rw [addWithCarry64_false_c]
  · intro k hk
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    s'.pstate.c = s.pstate.c ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem eval_chunk_bound (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible [a.toNat] (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Contract.project e f evs =
        { status := (f.readReg64 (argReg 0)).toNat
          after := fun p => f.mem.read8 p
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      evs.length = (if 2 ^ 64 ≤ a.toNat + 25 then 6 else 7) ∧
      (∀ p, f.mem.read8 p = m p) ∧
      (boundNat a.toNat < 2 ^ 64 → (f.readReg64 (argReg 0)).toNat = boundNat a.toNat) ∧
      (2 ^ 64 ≤ boundNat a.toNat → (f.readReg64 (argReg 0)).toNat < 2 ^ 64) ∧
      Contract.Returned e f ∧
      f.pstate.c = decide (2 ^ 64 ≤ boundNat (e.state.readReg64 (argReg 0)).toNat) := by
  rcases hfix with ⟨hprog, htext, hentry, hmk⟩
  have hload := hadm.loaded
  have hrun := hadm.running
  have hpc := hadm.pc
  have hmem := hadm.memory
  have hx0 := hadm.argRegs 0 (by simp)
  rw [hprog] at hload
  have f0 := fetch_word_at e.base words0 e.state.mem hload ⟨0, by decide⟩
  have f1 := fetch_word_at e.base words0 e.state.mem hload ⟨1, by decide⟩
  have f2 := fetch_word_at e.base words0 e.state.mem hload ⟨2, by decide⟩
  have f3 := fetch_word_at e.base words0 e.state.mem hload ⟨3, by decide⟩
  have f4 := fetch_word_at e.base words0 e.state.mem hload ⟨4, by decide⟩
  have f5 := fetch_word_at e.base words0 e.state.mem hload ⟨5, by decide⟩
  have f6 := fetch_word_at e.base words0 e.state.mem hload ⟨6, by decide⟩
  rw [decode_word0] at f0
  rw [decode_word1] at f1
  rw [decode_word2] at f2
  rw [decode_word3] at f3
  rw [decode_word4] at f4
  rw [decode_word5] at f5
  rw [decode_word6] at f6
  rw [← hprog] at f0 f1 f2 f3 f4 f5 f6
  obtain ⟨s0, hs0_eq⟩ : ∃ s0, s0 = e.state := ⟨_, rfl⟩
  have hs0_pc : s0.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hs0_eq]; simpa [hentry] using hpc
  have hs0_run : s0.status = .Running := by rw [hs0_eq]; exact hrun
  have hx0_s0 : s0.readReg64 (.gpr 0#5) = a.toBitVec := by
    rw [hs0_eq]; simpa [argReg] using hx0
  have ha_nat : a.toBitVec.toNat = a.toNat := by simp
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_pc0, hs1_x9, hs1_keep, hs1_mem, hs1_sp, hs1_run⟩ := step_i0 e.prog s0
  rw [← hs1_eq] at hs1_pc0 hs1_x9 hs1_keep hs1_mem hs1_sp hs1_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hs0_pc]; bv_omega
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = a.toBitVec := by
    rw [hs1_keep 0#5 (by decide), hx0_s0]
  rw [hx0_s0] at hs1_x9
  rw [hs0_run] at hs1_run
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_pc0, hs2_z, hs2_keep, hs2_mem, hs2_sp, hs2_run⟩ := step_i1 e.prog s1
  rw [← hs2_eq] at hs2_pc0 hs2_z hs2_keep hs2_mem hs2_sp hs2_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc]; bv_omega
  rw [hs1_x0] at hs2_z
  rw [hs1_run] at hs2_run
  let ceilVec : BitVec 64 :=
    (a.toBitVec >>> 16) + if (a.toBitVec &&& 0xffff#64) == 0#64 then 0#64 else 1#64
  have hceilVec : ceilVec.toNat = (a.toNat + 65535) / 65536 := by
    have := ceil_bitvec_eq a.toBitVec
    simpa [ceilVec, ha_nat] using this
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_pc0, hs3_x9, hs3_keep, hs3_mem, hs3_sp, hs3_run⟩ := step_i2 e.prog s2
  rw [← hs3_eq] at hs3_pc0 hs3_x9 hs3_keep hs3_mem hs3_sp hs3_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc]; bv_omega
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = a.toBitVec := by
    rw [hs3_keep 0#5 (by decide), hs2_keep 0#5, hs1_x0]
  have hs3_x9_val : s3.readReg64 (.gpr 9#5) = ceilVec := by
    rw [hs3_x9, hs2_z, hs2_keep 9#5, hs1_x9]
    by_cases hz : ((a.toBitVec &&& 0xffff#64) == 0#64) = true
    · simp only [hz, ↓reduceIte, BitVec.add_zero, ceilVec]
    · have hzf : ((a.toBitVec &&& 0xffff#64) == 0#64) = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, ceilVec]
  rw [hs2_run] at hs3_run
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_pc0, hs4_x0, hs4_c, hs4_keep, hs4_mem, hs4_sp, hs4_run⟩ := step_i3 e.prog s3
  rw [← hs4_eq] at hs4_pc0 hs4_x0 hs4_c hs4_keep hs4_mem hs4_sp hs4_run
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc0, hs3_pc]; bv_omega
  rw [hs3_x0] at hs4_x0 hs4_c
  rw [ha_nat] at hs4_c
  have hs4_x9 : s4.readReg64 (.gpr 9#5) = ceilVec := by
    rw [hs4_keep 9#5 (by decide), hs3_x9_val]
  rw [hs3_run] at hs4_run
  have hs4_keep_all : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 9#5 →
      s4.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk0 hk9
    rw [hs4_keep k hk0, hs3_keep k hk9, hs2_keep k, hs1_keep k hk9]
  have hshl : (ceilVec <<< 3).toNat = 8 * ((a.toNat + 65535) / 65536) := by
    have hlt : ceilVec.toNat ≤ 2 ^ 48 := by
      rw [hceilVec]; have := a.toBitVec.isLt; omega
    rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega), hceilVec]
    omega
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 25
  · have hc_true : s4.pstate.c = true := by simp [hs4_c, hov1]
    obtain ⟨hs5_pc0, hs5_c, hs5_keep, hs5_mem, hs5_sp, hs5_run⟩ := step_i4_taken e.prog s4 hc_true
    rw [← hs5_eq] at hs5_pc0 hs5_c hs5_keep hs5_mem hs5_sp hs5_run
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs5_pc0, hs4_pc]; bv_omega
    rw [hs4_run] at hs5_run
    obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i6 s5 := ⟨_, rfl⟩
    obtain ⟨hf_pc0, hf_c, hf_keep, hf_mem, hf_sp, hf_run⟩ := step_i6 e.prog s5
    rw [← hf_eq] at hf_pc0 hf_c hf_keep hf_mem hf_sp hf_run
    rw [hs5_run] at hf_run
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i6 s5] := by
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
      exact .last hs5_run (by rw [hs5_pc, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f6) rfl (by rw [← hf_eq]; exact hf_run)
    have hmem_f : ∀ p, f.mem.read8 p = m p := by
      intro p
      rw [hf_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
      exact hmem p
    have hsp_0 : s0.sp = e.state.sp := by rw [hs0_eq]
    have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp_0]
    have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hs1_sp, hsp_0]
    have hsp_3 : s3.sp = e.state.sp := by rw [hs3_sp, hs2_sp, hs1_sp, hsp_0]
    have hsp_4 : s4.sp = e.state.sp := by rw [hs4_sp, hs3_sp, hs2_sp, hs1_sp, hsp_0]
    have hsp_5 : s5.sp = e.state.sp := by rw [hs5_sp, hs4_sp, hs3_sp, hs2_sp, hs1_sp, hsp_0]
    have hbn : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    refine ⟨f, _, hwalk, ?_, by simp [hov1], hmem_f, ?_, ?_, ?_, ?_⟩
    · simp only [Contract.project, Contract.dataBytes, Contract.calls, Contract.stackUse, hmk,
        i0, i1, i2, i3, i4, i6, dataAccesses, isCall,
        List.flatMap_cons, List.flatMap_nil, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil, hsp_0, hsp_1, hsp_2, hsp_3, hsp_4, hsp_5,
        BitVec.sub_self, BitVec.toNat_zero, List.foldl_cons, List.foldl_nil, Nat.max_self,
        List.length_cons, List.length_nil]
      rfl
    · intro hlt; omega
    · intro _; exact (f.readReg64 (argReg 0)).isLt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc0, hs5_keep 30#5, hs4_keep_all 30#5 (by decide) (by decide), hs0_eq]; rfl
      · rw [hf_sp, hsp_5]
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hf_keep _, hs5_keep _, hs4_keep_all _ hk0 hk9, hs0_eq]
      · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
        rw [hf_keep 18#5, hs5_keep 18#5, hs4_keep_all 18#5 (by decide) (by decide), hs0_eq]
    · rw [hf_c, hs5_c, show (e.state.readReg64 (argReg 0)).toNat = a.toNat by
        rw [hx0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt a.toBitVec.isLt]
      simp [hbn]
  · have hc_false : s4.pstate.c = false := by simp [hs4_c, hov1]
    obtain ⟨hs5_pc0, hs5_keep, hs5_mem, hs5_sp, hs5_run⟩ := step_i4_fall e.prog s4 hc_false
    rw [← hs5_eq] at hs5_pc0 hs5_keep hs5_mem hs5_sp hs5_run
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc]; bv_omega
    rw [hs4_run] at hs5_run
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_pc0, hs6_x0, hs6_c, hs6_keep, hs6_mem, hs6_sp, hs6_run⟩ := step_i5 e.prog s5
    rw [← hs6_eq] at hs6_pc0 hs6_x0 hs6_c hs6_keep hs6_mem hs6_sp hs6_run
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc]; bv_omega
    rw [hs5_keep 0#5, hs5_keep 9#5, hs4_x0, hs4_x9] at hs6_x0 hs6_c
    rw [hs5_run] at hs6_run
    have hsum25 : (a.toBitVec + 25#64).toNat = a.toNat + 25 := by
      rw [BitVec.toNat_add, ha_nat]
      change (a.toNat + 25) % 2 ^ 64 = a.toNat + 25
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsum25, hshl] at hs6_c
    have hbn_eq : a.toNat + 25 + 8 * ((a.toNat + 65535) / 65536) = boundNat a.toNat := by
      unfold boundNat; omega
    rw [hbn_eq] at hs6_c
    obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    obtain ⟨hf_pc0, hf_c, hf_keep, hf_mem, hf_sp, hf_run⟩ := step_i6 e.prog s6
    rw [← hf_eq] at hf_pc0 hf_c hf_keep hf_mem hf_sp hf_run
    rw [hs6_run] at hf_run
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6] := by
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
      rw [depthAfter_flat 0 rfl rfl, ← hs5_eq]
      refine .step hs5_run (by rw [hs5_pc, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f5) (by decide) ?_
      rw [depthAfter_flat 0 rfl rfl, ← hs6_eq, hf_eq]
      exact .last hs6_run (by rw [hs6_pc, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact f6) rfl (by rw [← hf_eq]; exact hf_run)
    have hmem_f : ∀ p, f.mem.read8 p = m p := by
      intro p
      rw [hf_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
      exact hmem p
    have hsp_0 : s0.sp = e.state.sp := by rw [hs0_eq]
    have hsp_1 : s1.sp = e.state.sp := by rw [hs1_sp, hsp_0]
    have hsp_2 : s2.sp = e.state.sp := by rw [hs2_sp, hs1_sp, hsp_0]
    have hsp_3 : s3.sp = e.state.sp := by rw [hs3_sp, hs2_sp, hs1_sp, hsp_0]
    have hsp_4 : s4.sp = e.state.sp := by rw [hs4_sp, hs3_sp, hs2_sp, hs1_sp, hsp_0]
    have hsp_5 : s5.sp = e.state.sp := by rw [hs5_sp, hs4_sp, hs3_sp, hs2_sp, hs1_sp, hsp_0]
    have hsp_6 : s6.sp = e.state.sp := by rw [hs6_sp, hs5_sp, hs4_sp, hs3_sp, hs2_sp, hs1_sp, hsp_0]
    refine ⟨f, _, hwalk, ?_, by simp [hov1], hmem_f, ?_, ?_, ?_, ?_⟩
    · simp only [Contract.project, Contract.dataBytes, Contract.calls, Contract.stackUse, hmk,
        i0, i1, i2, i3, i4, i5, i6, dataAccesses, isCall,
        List.flatMap_cons, List.flatMap_nil, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        hsp_0, hsp_1, hsp_2, hsp_3, hsp_4, hsp_5, hsp_6,
        BitVec.sub_self, BitVec.toNat_zero, List.foldl_cons, List.foldl_nil, Nat.max_self,
        List.length_cons, List.length_nil]
      rfl
    · intro hlt
      change (f.readReg64 (.gpr 0#5)).toNat = boundNat a.toNat
      rw [hf_keep 0#5, hs6_x0, BitVec.toNat_add, hsum25, hshl, hbn_eq, Nat.mod_eq_of_lt hlt]
    · intro _; exact (f.readReg64 (argReg 0)).isLt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc0, hs6_keep 30#5 (by decide), hs5_keep 30#5,
          hs4_keep_all 30#5 (by decide) (by decide), hs0_eq]; rfl
      · rw [hf_sp, hsp_6]
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hf_keep _, hs6_keep _ hk0, hs5_keep _, hs4_keep_all _ hk0 hk9, hs0_eq]
      · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
        rw [hf_keep 18#5, hs6_keep 18#5 (by decide), hs5_keep 18#5,
          hs4_keep_all 18#5 (by decide) (by decide), hs0_eq]
    · rw [hf_c, hs6_c, show (e.state.readReg64 (argReg 0)).toNat = a.toNat by
        rw [hx0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt a.toBitVec.isLt]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hproj, hlen, hmem, hlt, hge, hret, hc⟩ :=
    eval_chunk_bound e m a hfix hadm
  have hsteps : evs.length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound; split <;> omega
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hwalk, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  refine ⟨?_, ⟨hret, hc⟩⟩
  refine
    { result := ⟨hmem, hlt, hge⟩
      writes := fun p hp => by simp at hp
      reads := fun p hp => by simp at hp
      unchanged := fun p _ _ _ => hmem p
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc' => by simp at hc'
      stack := Nat.zero_le _
      steps := hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ _ _ ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ _ _ hex1 hex2
  obtain ⟨f1', evs1, hwalk1, hproj1, hlen1, _, _, _, _, _⟩ := eval_chunk_bound e₁ m₁ a hfix1 hadm1
  obtain ⟨f2', evs2, hwalk2, hproj2, hlen2, _, _, _, _, _⟩ := eval_chunk_bound e₂ m₂ a hfix2 hadm2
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

end Lantern.Proofs.ARM64.lantern_chunk_bound

namespace Lantern.ARM64.lantern_chunk_bound

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ChunkBound.Args :=
  Lantern.Proofs.ARM64.lantern_chunk_bound.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ChunkBound.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_chunk_bound.stepBound

theorem equal : Lantern.Reference.ChunkBound.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_chunk_bound.equal

theorem publicTrace : Lantern.Reference.ChunkBound.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_chunk_bound.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ChunkBound.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_chunk_bound.nonVacuity

end Lantern.ARM64.lantern_chunk_bound
