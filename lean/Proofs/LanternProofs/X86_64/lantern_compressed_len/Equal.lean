import LanternReference.CompressedLen
import LanternModels.X86_64.lantern_compressed_lenImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compressed_len` on x86-64 (`x86-64-v1`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_compressed_len

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compressed_len
open Lantern.Reference
open Lantern.Reference.CompressedLen
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.CompressedLen.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

def instrAt : Nat → Option Instr
  | 0  => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | 3  => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 5  => some ⟨.mov .d (.reg .rcx) (.imm 6#64), 5⟩
  | 10 => some ⟨.muldiv .div .q (.reg .rcx), 3⟩
  | 13 => some ⟨.bin .add .q (.reg .r8) (.imm 32#64), 4⟩
  | 17 => some ⟨.jcc .b 3#64, 2⟩
  | 19 => some ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  | 22 => some ⟨.ret, 1⟩
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args where
  Env := Contract.Env
  Final := Cpu
  admissible e m a :=
    fixEnv e ∧
    Contract.Admissible [] (spec.readable m a) (spec.writable m a) e m ∧
    e.bound = spec.stackBound .x86_64 m a ∧
    e.cpu.regs.get .rax = a.toBitVec
  stack := Contract.stack
  exec := Contract.Exec
  returned e f :=
    Contract.Returned e f ∧
    f.flags.cf = decide (2 ^ 64 ≤ boundNat (e.cpu.regs.get .rax).toNat)
  samePublic e e' :=
    Contract.SamePublic e e' ∧ e.cpu.regs.get .rax = e'.cpu.regs.get .rax

private def i0 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def i3 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i5 : Instr := ⟨.mov .d (.reg .rcx) (.imm 6#64), 5⟩
private def i10 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def i13 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 32#64), 4⟩
private def i17 : Instr := ⟨.jcc .b 3#64, 2⟩
private def i19 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
private def i22 : Instr := ⟨.ret, 1⟩

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = s.regs.get .rax ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s = (s.setReg .q .r8 (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      let res := Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rdx res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]
    simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i5 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i5 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 6#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i5 s =
      (s.setReg .d .rcx (Value.trunc .d 6#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i5, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i10 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx = 6#64) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / 6) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = 6#64 := by
    simp [Cpu.readOperand, getReg_q, hrcx]
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / 6),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % 6)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h6 : (6#64 : Val).toNat = 6 := rfl
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h6, h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / 6 ≥ 2 ^ 64) := by
      have := (s.regs.get .rax).isLt; omega
    simp [hge]
  have heq : X86.step i10 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, i10, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_i13 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .r8).toNat + 32) ∧
    s'.regs.get .r8 = s.regs.get .r8 + 32#64 ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .r8) 32#64 s.flags)).setReg .q .r8
        (Flags.addResult .q (s.getReg .q .r8) 32#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i13, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i17_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = true)
    (hcan : canonical (s.rip + 2#64 + 3#64) = true) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = s.flags.cf ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i17 s = { s with rip := s.rip + 2#64 + 3#64 } := by
    simp [X86.step, hstop, i17, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i17_fall (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = s.flags.cf ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i17 s = s.setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i17, Op.lockIllegal, Cc.eval, hcf]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + (s.regs.get .r8).toNat) ∧
    s'.regs.get .rax = s.regs.get .rax + s.regs.get .r8 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) (s.getReg .q .r8) s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax) (s.getReg .q .r8))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i22 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = s.flags.cf ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.regs.get .rax = s.regs.get .rax ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i22 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i22, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact setReg_q_same s .rsp (s.regs.get .rsp + 8#64)
  · exact setReg_q_ne s .rsp .rax (s.regs.get .rsp + 8#64) (by decide)
  · intro g hg; exact setReg_q_ne s .rsp g (s.regs.get .rsp + 8#64) hg

private theorem no_acc_nonret (s : Cpu) (i : Instr)
    (hi : i = i0 ∨ i = i3 ∨ i = i5 ∨ i = i10 ∨ i = i13 ∨ i = i17 ∨ i = i19) :
    ∀ x ∈ accessOf i s, x.addresses = [] := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [accessOf, dataAccesses, operandAccess, i0, i3, i5, i10, i13, i17, i19]

private theorem no_call_any (i : Instr)
    (hi : i = i0 ∨ i = i3 ∨ i = i5 ∨ i = i10 ∨ i = i13 ∨ i = i17 ∨ i = i19 ∨ i = i22) :
    isCall i = false := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eval_compressed_len (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible [] (spec.readable m a) (spec.writable m a) e m)
    (hb : e.bound = spec.stackBound .x86_64 m a)
    (hrax : e.cpu.regs.get .rax = a.toBitVec) :
    ∃ f tr,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      Contract.project e f tr =
        { status := (f.regs.get .rax).toNat
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 8
          steps := tr.length } ∧
      tr.length = (if 2 ^ 64 ≤ a.toNat + 32 then 7 else 8) ∧
      (∀ p, f.mem.read p = m p) ∧
      (boundNat a.toNat < 2 ^ 64 → (f.regs.get .rax).toNat = boundNat a.toNat) ∧
      (2 ^ 64 ≤ boundNat a.toNat → (f.regs.get .rax).toNat < 2 ^ 64) ∧
      Contract.Returned e f ∧
      f.flags.cf = decide (2 ^ 64 ≤ boundNat (e.cpu.regs.get .rax).toNat) := by
  rcases hfix with ⟨htext, hentry, hfetch, hloaded, _⟩
  have hload := hadm.loaded
  rw [hloaded] at hload
  have hlive := hadm.live
  have hrip0 := hadm.pc
  have hmem := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have ha_nat : a.toBitVec.toNat = a.toNat := by simp
  have hrip0' : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hrip0
  have hcan22 : canonical (e.base + BitVec.ofNat 64 22) = true :=
    (hload.2 ⟨22, by decide⟩).1
  obtain ⟨s0, hs0_eq⟩ : ∃ s0, s0 = e.cpu := ⟨_, rfl⟩
  have hs0_live : s0.ms = none := by rw [hs0_eq]; exact hlive
  have hs0_rip : s0.rip = e.base + BitVec.ofNat 64 0 := by rw [hs0_eq]; exact hrip0'
  have hs0_df : s0.flags.df = false := by rw [hs0_eq]; exact hdf
  have hs0_rax : s0.regs.get .rax = a.toBitVec := by rw [hs0_eq]; exact hrax
  -- i0: mov %rax, %r8
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s0 0 i0
      (by rw [hs0_eq]; exact hload) hs0_rip rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r8, hs1_keep⟩ := step_i0 s0 hs0_live
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_r8 hs1_keep
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by rw [hs1_rip0, hs0_rip, BitVec.add_assoc]; rfl
  -- i3: xor %edx, %edx
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3
      (by rw [hs1_mem, hs0_eq]; exact hload) hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rdx, hs2_keep⟩ := step_i3 s1 hs1_live
  rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_rdx hs2_keep
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 5 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; rfl
  -- i5: mov $6, %ecx
  have hf5 : e.fetch s2 = some i5 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 5 i5
      (by rw [hs2_mem, hs1_mem, hs0_eq]; exact hload) hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i5 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rcx, hs3_keep⟩ := step_i5 s2 hs2_live
  rw [← hs3_eq] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_rcx hs3_keep
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 10 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; rfl
  have hs3_rdx : s3.regs.get .rdx = 0#64 := by rw [hs3_keep .rdx (by decide), hs2_rdx]
  have hs3_rax : s3.regs.get .rax = a.toBitVec := by
    rw [hs3_keep .rax (by decide), hs2_keep .rax (by decide), hs1_keep .rax (by decide), hs0_rax]
  have hs3_r8 : s3.regs.get .r8 = a.toBitVec := by
    rw [hs3_keep .r8 (by decide), hs2_keep .r8 (by decide), hs1_r8, hs0_rax]
  -- i10: div %rcx
  have hf10 : e.fetch s3 = some i10 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 10 i10
      (by rw [hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact hload) hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i10 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rax0, hs4_keep⟩ :=
    step_i10 s3 hs3_live hs3_rdx hs3_rcx
  rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_rax0 hs4_keep
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 13 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs4_rax0, hs3_rax, ha_nat]
  have hs4_r8 : s4.regs.get .r8 = a.toBitVec := by
    rw [hs4_keep .r8 (by decide) (by decide), hs3_r8]
  -- i13: add $32, %r8
  have hf13 : e.fetch s4 = some i13 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 13 i13
      (by rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact hload) hs4_rip rfl (by decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i13 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_cf0, hs5_r8_0, hs5_keep⟩ := step_i13 s4 hs4_live
  rw [← hs5_eq] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_cf0 hs5_r8_0 hs5_keep
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 17 := by rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
  have hs5_cf : s5.flags.cf = decide (2 ^ 64 ≤ a.toNat + 32) := by
    rw [hs5_cf0, hs4_r8, ha_nat]
  have hs5_r8 : s5.regs.get .r8 = a.toBitVec + 32#64 := by rw [hs5_r8_0, hs4_r8]
  have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (a.toNat / 6) := by
    rw [hs5_keep .rax (by decide), hs4_rax]
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs5_keep .rsp (by decide), hs4_keep .rsp (by decide) (by decide),
      hs3_keep .rsp (by decide), hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
  have hs5_saved : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hgr8 : g ≠ .r8 := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hgrdx : g ≠ .rdx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hgrcx : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hgrax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hs5_keep g hgr8, hs4_keep g hgrax hgrdx, hs3_keep g hgrcx, hs2_keep g hgrdx,
      hs1_keep g hgr8, hs0_eq]
  have hs5_mem_eq : s5.mem = e.cpu.mem := by
    rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
  -- i17: jc +3
  have hf17 : e.fetch s5 = some i17 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 17 i17
      (by rw [hs5_mem_eq]; exact hload) hs5_rip rfl (by decide)
  have h45 : Run e.fetch s4 [(s4.rip, i13)] s5 :=
    .step hs4_live hf13 (by rw [← hs5_eq]; exact .nil s5)
  have h35 : Run e.fetch s3 [(s3.rip, i10), (s4.rip, i13)] s5 :=
    .step hs3_live hf10 (by rw [← hs4_eq]; exact h45)
  have h25 : Run e.fetch s2 [(s2.rip, i5), (s3.rip, i10), (s4.rip, i13)] s5 :=
    .step hs2_live hf5 (by rw [← hs3_eq]; exact h35)
  have h15 : Run e.fetch s1 [(s1.rip, i3), (s2.rip, i5), (s3.rip, i10), (s4.rip, i13)] s5 :=
    .step hs1_live hf3 (by rw [← hs2_eq]; exact h25)
  have hpreRun : Run e.fetch s0
      [(s0.rip, i0), (s1.rip, i3), (s2.rip, i5), (s3.rip, i10), (s4.rip, i13)] s5 :=
    .step hs0_live hf0 (by rw [← hs1_eq]; exact h15)
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 32
  · have hcf_t : s5.flags.cf = true := by rw [hs5_cf]; exact decide_eq_true hov1
    have hcan_j : canonical (s5.rip + 2#64 + 3#64) = true := by
      have : s5.rip + 2#64 + 3#64 = e.base + BitVec.ofNat 64 22 := by
        rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [this]; exact hcan22
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i17 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_cf, hs6_keep⟩ :=
      step_i17_taken s5 hs5_live hcf_t hcan_j
    rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_cf hs6_keep
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hf22 : e.fetch s6 = some i22 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 22 i22
        (by rw [hs6_mem, hs5_mem_eq]; exact hload) hs6_rip rfl (by decide)
    obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i22 s6 := ⟨_, rfl⟩
    have hretcan6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
      rw [hs6_mem, hs5_mem_eq, hs6_keep .rsp, hs5_rsp]; exact hretcan
    obtain ⟨_hf_live, hf_mem, hf_rip, hf_df, hf_cf, hf_rsp, hf_rax, hf_keep⟩ :=
      step_i22 s6 hs6_live hretcan6
    rw [← hf_eq] at hf_mem hf_rip hf_df hf_cf hf_rsp hf_rax hf_keep
    let tr : List (Val × Instr) :=
      [(s0.rip, i0), (s1.rip, i3), (s2.rip, i5), (s3.rip, i10), (s4.rip, i13),
        (s5.rip, i17), (s6.rip, i22)]
    have h6f : Run e.fetch s6 [(s6.rip, i22)] f :=
      .step hs6_live hf22 (by rw [← hf_eq]; exact .nil f)
    have h5f : Run e.fetch s5 [(s5.rip, i17), (s6.rip, i22)] f :=
      .step hs5_live hf17 (by rw [← hs6_eq]; exact h6f)
    have hrun : Run e.fetch e.cpu tr f := by
      rw [← hs0_eq]
      exact hpreRun.append h5f
    have hclo : closes 0 tr = true := by
      simp [tr, closes, isReturn, isCall, i0, i3, i5, i10, i13, i17, i22]
    have hobs : observe e.cpu (tr.map Prod.snd) =
        [(s0, i0), (s1, i3), (s2, i5), (s3, i10), (s4, i13), (s5, i17), (s6, i22)] := by
      rw [← hs0_eq]
      simp [tr, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
    have hmem_f : f.mem = e.cpu.mem := by rw [hf_mem, hs6_mem, hs5_mem_eq]
    have hret_filter := ret_accesses_filtered e s6 i22 rfl (by rw [hb]; simp [spec]) (by rw [hb]; simp [spec])
      (by rw [hs6_keep .rsp, hs5_rsp])
    have hreads : Contract.dataBytes e false (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs]
      change Contract.dataBytes e false
        ([(s0, i0), (s1, i3), (s2, i5), (s3, i10), (s4, i13), (s5, i17)] ++ [(s6, i22)]) = []
      rw [dataBytes_append, dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hx
        rcases hx with h | h | h | h | h | h
        · exact no_acc_nonret s0 i0 (Or.inl rfl) x h
        · exact no_acc_nonret s1 i3 (Or.inr (Or.inl rfl)) x h
        · exact no_acc_nonret s2 i5 (Or.inr (Or.inr (Or.inl rfl))) x h
        · exact no_acc_nonret s3 i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x h
        · exact no_acc_nonret s4 i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) x h
        · exact no_acc_nonret s5 i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) x h),
        List.nil_append]
      exact hret_filter.1
    have hwrites : Contract.dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs]
      change Contract.dataBytes e true
        ([(s0, i0), (s1, i3), (s2, i5), (s3, i10), (s4, i13), (s5, i17)] ++ [(s6, i22)]) = []
      rw [dataBytes_append, dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hx
        rcases hx with h | h | h | h | h | h
        · exact no_acc_nonret s0 i0 (Or.inl rfl) x h
        · exact no_acc_nonret s1 i3 (Or.inr (Or.inl rfl)) x h
        · exact no_acc_nonret s2 i5 (Or.inr (Or.inr (Or.inl rfl))) x h
        · exact no_acc_nonret s3 i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x h
        · exact no_acc_nonret s4 i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) x h
        · exact no_acc_nonret s5 i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) x h),
        List.nil_append]
      exact hret_filter.2
    have hcalls : Contract.calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs]
      refine calls_eq_nil_of_no_call e _ ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_call_any i0 (Or.inl rfl)
      · exact no_call_any i3 (Or.inr (Or.inl rfl))
      · exact no_call_any i5 (Or.inr (Or.inr (Or.inl rfl)))
      · exact no_call_any i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact no_call_any i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact no_call_any i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact no_call_any i22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    have hstack : Contract.stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
      rw [hobs]
      refine stackUse_eq_of_const e _ 8 ?_ (by simp)
      intro x hx
      have hxs : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs0_eq ▸ rfl
        · rw [hs1_keep .rsp (by decide), hs0_eq]
        · rw [hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
        · rw [hs3_keep .rsp (by decide), hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
        · rw [hs4_keep .rsp (by decide) (by decide), hs3_keep .rsp (by decide),
            hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
        · exact hs5_rsp
        · rw [hs6_keep .rsp, hs5_rsp]
      rw [hxs]
      change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
    have hbound_ge : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    refine ⟨f, tr, hrun, hclo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_call_any i0 (Or.inl rfl)
      · exact no_call_any i3 (Or.inr (Or.inl rfl))
      · exact no_call_any i5 (Or.inr (Or.inr (Or.inl rfl)))
      · exact no_call_any i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact no_call_any i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact no_call_any i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact no_call_any i22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · unfold Contract.project
      simp only [hmem_f, funext hmem, hreads, hwrites, hcalls, hstack]
    · simp [tr, hov1]
    · intro p; rw [hmem_f, hmem]
    · intro hlt; omega
    · intro _; exact (f.regs.get .rax).isLt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs6_mem, hs5_mem_eq, hs6_keep .rsp, hs5_rsp]
      · rw [hf_rsp, hs6_keep .rsp, hs5_rsp]; rfl
      · intro g hg
        have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [hf_keep g hgrsp, hs6_keep g, hs5_saved g hg]
      · rw [hf_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hs0_df]
    · rw [hf_cf, hs6_cf, hcf_t, hrax, ha_nat]
      exact (decide_eq_true hbound_ge).symm
  · have hcf_f : s5.flags.cf = false := by rw [hs5_cf]; exact decide_eq_false hov1
    have hlt1 : a.toNat + 32 < 2 ^ 64 := by omega
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i17 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_cf, hs6_keep⟩ :=
      step_i17_fall s5 hs5_live hcf_f
    rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_cf hs6_keep
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 19 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; rfl
    have hf19 : e.fetch s6 = some i19 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 19 i19
        (by rw [hs6_mem, hs5_mem_eq]; exact hload) hs6_rip rfl (by decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i19 s6 := ⟨_, rfl⟩
    obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_cf0, hs7_rax0, hs7_keep⟩ :=
      step_i19 s6 hs6_live
    rw [← hs7_eq] at hs7_live hs7_mem hs7_rip0 hs7_df hs7_cf0 hs7_rax0 hs7_keep
    have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 22 := by
      rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; rfl
    have hf22 : e.fetch s7 = some i22 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 22 i22
        (by rw [hs7_mem, hs6_mem, hs5_mem_eq]; exact hload) hs7_rip rfl (by decide)
    obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i22 s7 := ⟨_, rfl⟩
    have hretcan7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
      rw [hs7_mem, hs6_mem, hs5_mem_eq, hs7_keep .rsp (by decide), hs6_keep .rsp, hs5_rsp]
      exact hretcan
    obtain ⟨_hf_live, hf_mem, hf_rip, hf_df, hf_cf, hf_rsp, hf_rax, hf_keep⟩ :=
      step_i22 s7 hs7_live hretcan7
    rw [← hf_eq] at hf_mem hf_rip hf_df hf_cf hf_rsp hf_rax hf_keep
    have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (a.toNat / 6) := by
      rw [hs6_keep .rax, hs5_rax]
    have hs6_r8 : s6.regs.get .r8 = a.toBitVec + 32#64 := by
      rw [hs6_keep .r8, hs5_r8]
    have hs6_r8_nat : (s6.regs.get .r8).toNat = a.toNat + 32 := by
      rw [hs6_r8, BitVec.toNat_add, ha_nat]
      change (a.toNat + 32) % 2 ^ 64 = a.toNat + 32
      exact Nat.mod_eq_of_lt hlt1
    have hs6_rax_nat : (s6.regs.get .rax).toNat = a.toNat / 6 := by
      rw [hs6_rax, BitVec.toNat_ofNat]
      have : a.toNat / 6 < 2 ^ 64 := by have := a.toBitVec.isLt; omega
      exact Nat.mod_eq_of_lt this
    have hf_rax_nat : (f.regs.get .rax).toNat = (boundNat a.toNat) % 2 ^ 64 := by
      rw [hf_rax, hs7_rax0, BitVec.toNat_add, hs6_rax_nat, hs6_r8_nat]
      unfold boundNat
      congr 1; omega
    have hf_cf_eq : f.flags.cf = decide (2 ^ 64 ≤ boundNat a.toNat) := by
      rw [hf_cf, hs7_cf0, hs6_rax_nat, hs6_r8_nat]
      unfold boundNat
      congr 1; apply propext; omega
    let tr : List (Val × Instr) :=
      [(s0.rip, i0), (s1.rip, i3), (s2.rip, i5), (s3.rip, i10), (s4.rip, i13),
        (s5.rip, i17), (s6.rip, i19), (s7.rip, i22)]
    have h7f : Run e.fetch s7 [(s7.rip, i22)] f :=
      .step hs7_live hf22 (by rw [← hf_eq]; exact .nil f)
    have h6f : Run e.fetch s6 [(s6.rip, i19), (s7.rip, i22)] f :=
      .step hs6_live hf19 (by rw [← hs7_eq]; exact h7f)
    have h5f : Run e.fetch s5 [(s5.rip, i17), (s6.rip, i19), (s7.rip, i22)] f :=
      .step hs5_live hf17 (by rw [← hs6_eq]; exact h6f)
    have hrun : Run e.fetch e.cpu tr f := by
      rw [← hs0_eq]
      exact hpreRun.append h5f
    have hclo : closes 0 tr = true := by
      simp [tr, closes, isReturn, isCall, i0, i3, i5, i10, i13, i17, i19, i22]
    have hobs : observe e.cpu (tr.map Prod.snd) =
        [(s0, i0), (s1, i3), (s2, i5), (s3, i10), (s4, i13), (s5, i17), (s6, i19), (s7, i22)] := by
      rw [← hs0_eq]
      simp [tr, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq]
    have hmem_f : f.mem = e.cpu.mem := by rw [hf_mem, hs7_mem, hs6_mem, hs5_mem_eq]
    have hret_filter := ret_accesses_filtered e s7 i22 rfl (by rw [hb]; simp [spec]) (by rw [hb]; simp [spec])
      (by rw [hs7_keep .rsp (by decide), hs6_keep .rsp, hs5_rsp])
    have hreads : Contract.dataBytes e false (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs]
      change Contract.dataBytes e false
        ([(s0, i0), (s1, i3), (s2, i5), (s3, i10), (s4, i13), (s5, i17), (s6, i19)] ++
          [(s7, i22)]) = []
      rw [dataBytes_append, dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hx
        rcases hx with h | h | h | h | h | h | h
        · exact no_acc_nonret s0 i0 (Or.inl rfl) x h
        · exact no_acc_nonret s1 i3 (Or.inr (Or.inl rfl)) x h
        · exact no_acc_nonret s2 i5 (Or.inr (Or.inr (Or.inl rfl))) x h
        · exact no_acc_nonret s3 i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x h
        · exact no_acc_nonret s4 i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) x h
        · exact no_acc_nonret s5 i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) x h
        · exact no_acc_nonret s6 i19
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) x h),
        List.nil_append]
      exact hret_filter.1
    have hwrites : Contract.dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs]
      change Contract.dataBytes e true
        ([(s0, i0), (s1, i3), (s2, i5), (s3, i10), (s4, i13), (s5, i17), (s6, i19)] ++
          [(s7, i22)]) = []
      rw [dataBytes_append, dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hx
        rcases hx with h | h | h | h | h | h | h
        · exact no_acc_nonret s0 i0 (Or.inl rfl) x h
        · exact no_acc_nonret s1 i3 (Or.inr (Or.inl rfl)) x h
        · exact no_acc_nonret s2 i5 (Or.inr (Or.inr (Or.inl rfl))) x h
        · exact no_acc_nonret s3 i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x h
        · exact no_acc_nonret s4 i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) x h
        · exact no_acc_nonret s5 i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) x h
        · exact no_acc_nonret s6 i19
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) x h),
        List.nil_append]
      exact hret_filter.2
    have hcalls : Contract.calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs]
      refine calls_eq_nil_of_no_call e _ ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_call_any i0 (Or.inl rfl)
      · exact no_call_any i3 (Or.inr (Or.inl rfl))
      · exact no_call_any i5 (Or.inr (Or.inr (Or.inl rfl)))
      · exact no_call_any i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact no_call_any i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact no_call_any i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact no_call_any i19 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact no_call_any i22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    have hstack : Contract.stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
      rw [hobs]
      refine stackUse_eq_of_const e _ 8 ?_ (by simp)
      intro x hx
      have hxs : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs0_eq ▸ rfl
        · rw [hs1_keep .rsp (by decide), hs0_eq]
        · rw [hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
        · rw [hs3_keep .rsp (by decide), hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
        · rw [hs4_keep .rsp (by decide) (by decide), hs3_keep .rsp (by decide),
            hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
        · exact hs5_rsp
        · rw [hs6_keep .rsp, hs5_rsp]
        · rw [hs7_keep .rsp (by decide), hs6_keep .rsp, hs5_rsp]
      rw [hxs]
      change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
    refine ⟨f, tr, hrun, hclo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_call_any i0 (Or.inl rfl)
      · exact no_call_any i3 (Or.inr (Or.inl rfl))
      · exact no_call_any i5 (Or.inr (Or.inr (Or.inl rfl)))
      · exact no_call_any i10 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact no_call_any i13 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact no_call_any i17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact no_call_any i19 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact no_call_any i22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · unfold Contract.project
      simp only [hmem_f, funext hmem, hreads, hwrites, hcalls, hstack]
    · simp [tr, hov1]
    · intro p; rw [hmem_f, hmem]
    · intro hlt; rw [hf_rax_nat, Nat.mod_eq_of_lt hlt]
    · intro _; exact (f.regs.get .rax).isLt
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs7_mem, hs6_mem, hs5_mem_eq, hs7_keep .rsp (by decide),
          hs6_keep .rsp, hs5_rsp]
      · rw [hf_rsp, hs7_keep .rsp (by decide), hs6_keep .rsp, hs5_rsp]; rfl
      · intro g hg
        have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [hf_keep g hgrsp, hs7_keep g (fun h => by subst h; simp [sysvCalleeSaved] at hg),
          hs6_keep g, hs5_saved g hg]
      · rw [hf_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hs0_df]
    · rw [hf_cf_eq, hrax, ha_nat]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm, hb, hrax⟩
  obtain ⟨f, tr, hrun, hclo, _hnc, hproj, hlen, _hmem, hlt, hge, hret, hcf⟩ :=
    eval_compressed_len e m a hfix hadm hb hrax
  have hsteps : tr.length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound; split <;> omega
  refine ⟨⟨f, Contract.project e f tr, ⟨tr, hrun, hclo, rfl⟩⟩, ?_⟩
  rintro f' run ⟨tr', hrun', hclo', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hclo hrun' hclo'
  rw [hproj]
  refine ⟨?_, ⟨hret, hcf⟩⟩
  refine
    { result := ⟨fun _ => rfl, hlt, hge⟩
      writes := fun p hp => by simp at hp
      reads := fun p hp => by simp at hp
      unchanged := fun _ _ _ _ => rfl
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp at hc
      stack := by simp [spec]
      steps := hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ _ _ ⟨hfix1, hadm1, hb1, hrax1⟩ ⟨hfix2, hadm2, hb2, hrax2⟩
    _ _ hex1 hex2
  obtain ⟨f1', tr1, hrun1, hclo1, _hnc1, hproj1, hlen1, _, _, _, _, _⟩ :=
    eval_compressed_len e₁ m₁ a hfix1 hadm1 hb1 hrax1
  obtain ⟨f2', tr2, hrun2, hclo2, _hnc2, hproj2, hlen2, _, _, _, _, _⟩ :=
    eval_compressed_len e₂ m₂ a hfix2 hadm2 hb2 hrax2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclo1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclo2 hr2' hc2'
  rw [hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, hlen1.trans hlen2.symm⟩

private theorem bytes0_mem_read_all :
    ∀ k : Fin bytes0.size,
      let base : Val := 0x1000#64
      let mem : Mem :=
        { bytes := (List.finRange bytes0.size).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
      canonical (base + BitVec.ofNat 64 k.val) = true ∧
      mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes0[k.val].toNat := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := (0 : UInt64)
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let cpu : Cpu :=
    { regs := (({} : Regs).set .rsp rsp).set .rax (0#64)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  refine ⟨e, mem.read, a, trivial, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, by decide⟩
  refine
    { valid := trivial
      loaded := ⟨by decide, bytes0_mem_read_all⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun _ h => by simp at h
      argValues := fun i hi => by simp at hi
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
          simpa [Contract.stack, Contract.stackLow, e, cpu, rsp] using hp
        refine ⟨?_, fun h => h, fun h => h⟩
        change ¬(p - 0x1000#64).toNat < 23
        bv_omega
      dataApart := fun _ h => False.elim h
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr hp, hp⟩
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.Proofs.X86_64.lantern_compressed_len

namespace Lantern.X86_64.lantern_compressed_len

abbrev machine : Lantern.Contract.Machine Lantern.Reference.CompressedLen.Args :=
  Lantern.Proofs.X86_64.lantern_compressed_len.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.CompressedLen.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compressed_len.stepBound

theorem equal : Lantern.Reference.CompressedLen.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compressed_len.equal

theorem publicTrace : Lantern.Reference.CompressedLen.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compressed_len.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.CompressedLen.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compressed_len.nonVacuity

end Lantern.X86_64.lantern_compressed_len
