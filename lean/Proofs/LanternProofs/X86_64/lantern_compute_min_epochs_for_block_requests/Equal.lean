import X86.Theorems
import LanternReference.ComputeMinEpochsForBlockRequests
import LanternModels.X86_64.lantern_compute_min_epochs_for_block_requestsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_min_epochs_for_block_requests` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across `phase0..fulu` (`bytes0`, 31 bytes) and
`gloas` (`bytes1`, 77 bytes) and both presets (`mainnet`, `minimal`), covering all
7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_compute_min_epochs_for_block_requests

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_min_epochs_for_block_requests
open Lantern.Reference
open Lantern.Reference.ComputeMinEpochsForBlockRequests
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMinEpochsForBlockRequests.spec

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.fork == .gloas then 22 else 7

def variantBytes (v : Variant) : ByteArray :=
  if v.imageIdx = 0 then bytes0 else bytes1

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) : decide (v.imageIdx ≠ 0) = decide (fk = .gloas) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hfk <;> decide

private theorem bytes0_size : bytes0.size = 31 := by decide
private theorem bytes1_size : bytes1.size = 77 := by decide

-- Pre-Gloas instructions (`bytes0`)
private abbrev p0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0xa0#64 }), 7⟩
private abbrev p7  : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 1#8), 3⟩
private abbrev p10 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x80#64 }), 7⟩
private abbrev p17 : Instr := ⟨.jcc .b 6#64, 2⟩
private abbrev p19 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private abbrev p22 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev p24 : Instr := ⟨.ret, 1⟩
private abbrev p25 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev p30 : Instr := ⟨.ret, 1⟩

def instrAtPre : Nat → Option Instr
  | 0  => some p0
  | 7  => some p7
  | 10 => some p10
  | 17 => some p17
  | 19 => some p19
  | 22 => some p22
  | 24 => some p24
  | 25 => some p25
  | 30 => some p30
  | _  => none

-- Gloas instructions (`bytes1`)
private abbrev g0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0x558#64 }), 7⟩
private abbrev g7  : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 0x560#64 }), 7⟩
private abbrev g14 : Instr := ⟨.mov .d (.reg .rcx) (.imm 3#64), 5⟩
private abbrev g19 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
private abbrev g22 : Instr := ⟨.jcc .b 0x2f#64, 2⟩
private abbrev g24 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private abbrev g27 : Instr := ⟨.muldiv .mul .q (.reg .r9), 3⟩
private abbrev g30 : Instr := ⟨.jcc .b 0x27#64, 2⟩
private abbrev g32 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩
private abbrev g35 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .r9), 3⟩
private abbrev g38 : Instr := ⟨.jcc .b 0x1f#64, 2⟩
private abbrev g40 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩
private abbrev g43 : Instr := ⟨.jcc .b 0x1a#64, 2⟩
private abbrev g45 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private abbrev g48 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private abbrev g50 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private abbrev g53 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 1#8), 3⟩
private abbrev g56 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x80#64 }), 7⟩
private abbrev g63 : Instr := ⟨.jcc .b 6#64, 2⟩
private abbrev g65 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private abbrev g68 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev g70 : Instr := ⟨.ret, 1⟩
private abbrev g71 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev g76 : Instr := ⟨.ret, 1⟩

def instrAtGloas : Nat → Option Instr
  | 0  => some g0
  | 7  => some g7
  | 14 => some g14
  | 19 => some g19
  | 22 => some g22
  | 24 => some g24
  | 27 => some g27
  | 30 => some g30
  | 32 => some g32
  | 35 => some g35
  | 38 => some g38
  | 40 => some g40
  | 43 => some g43
  | 45 => some g45
  | 48 => some g48
  | 50 => some g50
  | 53 => some g53
  | 56 => some g56
  | 63 => some g63
  | 65 => some g65
  | 68 => some g68
  | 70 => some g70
  | 71 => some g71
  | 76 => some g76
  | _  => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  let isGloas := decide (v.imageIdx ≠ 0)
  let fnInstr := if isGloas then instrAtGloas else instrAtPre
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs fnInstr e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def ForkMatch (e : Env) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ ForkMatch e a.fork }

/-! ## Generic Step Lemmas -/

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem step_mov_load (dst : GPR) (disp : Val) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := disp }), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = s.flags.cf ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rdi + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := disp }), 7⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rdi + disp))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_reg (dst src : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = s.flags.cf ∧
    s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s =
      (s.setReg .q dst (s.getReg .q src)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_imm3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step g14 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 3#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step g14 s =
      (s.setReg .d .rcx (Value.trunc .d 3#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_shr1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step p7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax >>> 1 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_shift_reg_nonzero .shr .q .rax 1#8 (len := 3) hlive (by decide)
  rw [show p7 = ⟨.shift .shr .q (.reg .rax) (.imm8 1#8), 3⟩ from rfl, h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.shiftCount, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_mem (disp : Val) (s : Cpu) (hlive : s.ms = none) :
    let v := s.mem.readSize .q (s.regs.get .rdi + disp)
    let cur := s.regs.get .rax
    let s' := X86.step ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := disp }), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ cur.toNat + v.toNat) ∧
    s'.regs.get .rax = cur + v ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := disp }), 7⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rdi + disp)) s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rdi + disp)))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_reg (dst src : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get dst).toNat + (s.regs.get src).toNat) ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.reg src), 3⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q dst) (s.getReg .q src) s.flags)).setReg .q dst
        (Flags.addResult .q (s.getReg .q dst) (s.getReg .q src))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem mulOverflow_iff (x y : BitVec 64) :
    Value.mulOverflow .q x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  unfold Value.mulOverflow Value.mulPair
  rw [uval_q, uval_q, show Size.q.bits = 64 from rfl]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hlt : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  by_cases h : 2 ^ 64 ≤ x.toNat * y.toNat
  · have hpos : 0 < x.toNat * y.toNat / 2 ^ 64 := Nat.div_pos h (by decide)
    have hne : BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) ≠ 0#64 := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
      change x.toNat * y.toNat / 2 ^ 64 = 0 at h1
      omega
    simp [h, hne]
  · have hz : x.toNat * y.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, hz]

private theorem mulPair_fst (x y : BitVec 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q, show Size.q.bits = 64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem mulPair_snd (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).2 = 0#64 := by
  unfold Value.mulPair
  rw [uval_q, uval_q, show Size.q.bits = 64 from rfl]
  have hq : x.toNat * y.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
  simp [hq]

private theorem step_mul_reg (src : GPR) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get src
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.reg src), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = Value.mulOverflow .q lo a ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    s'.regs.get .rdx = (Value.mulPair .q lo a).2 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.muldiv .mul .q (.reg src), 3⟩ s =
      let a := s.regs.get src
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem step_test_rcx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step g45 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get .rcx = 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_test_reg_reg .q .rcx .rcx (len := 3) hlive
  rw [show g45 = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ from rfl, h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.logic, Flags.fromResult, getReg_q]
  rw [BitVec.and_self, trunc_q]
  by_cases hz : s.regs.get .rcx = 0#64
  · rw [hz]; rfl
  · simp only [hz, decide_false]
    unfold Value.isZero
    rw [trunc_q]
    exact beq_false_of_ne hz

private theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step g50 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hdiv_pos : 0 < (s.regs.get .rcx).toNat :=
    Nat.pos_of_ne_zero (fun hz => hrcx (BitVec.eq_of_toNat_eq hz))
  have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
    have := (s.regs.get .rax).isLt
    have hle : (s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≤ (s.regs.get .rax).toNat :=
      Nat.div_le_self _ _
    omega
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    have hne : (s.regs.get .rcx).toNat ≠ 0 := by omega
    rw [h0, hbits]
    simp [hne, hge]
  have heq : X86.step g50 s =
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
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_jcc_taken (c : Cc) (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hev : Cc.eval c s.flags = true) (hcan : canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc c d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + d ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have h := step_jcc c d (len := 2) hlive (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hev : Cc.eval c s.flags = false) :
    let s' := X86.step ⟨.jcc c d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have h := step_jcc c d (len := 2) hlive (fun hc => by simp [hev] at hc)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_store_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_mov_eax4 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩ s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]; decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem mem_writeSize_preserves_loaded (bs : ByteArray)
    (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8) (hloaded : bytesLoaded bs base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; have := hloaded.1; omega)]
    exact k.isLt

private theorem readSize_q_writeSize_stack (mem : Mem) (a : Nat) (v rsp : Val)
    (hout : Fits a 8)
    (hnw : ∀ j, j < 8 → ¬Within a 8 (rsp + BitVec.ofNat 64 j)) :
    (mem.writeSize .q (addr a) v).readSize .q rsp = mem.readSize .q rsp := by
  unfold Mem.readSize Size.bytes
  have hfn : ∀ (k : Nat) (p : Val), (∀ j, j < k → ¬Within a 8 (p + BitVec.ofNat 64 j)) →
      (mem.writeSize .q (addr a) v).readN p k = mem.readN p k := by
    intro k
    induction k with
    | zero => intro p _; rfl
    | succ k ih =>
      intro p hp
      unfold Mem.readN
      have h0 : ¬Within a 8 p := by simpa using hp 0 (by omega)
      have hread0 := writeSize_q_unchanged mem a v hout p h0
      have hk : ∀ j, j < k → ¬Within a 8 ((p + 1) + BitVec.ofNat 64 j) := by
        intro j hj
        have := hp (j + 1) (by omega)
        have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        rwa [← heq]
      rw [hread0, ih (p + 1) hk]
  exact hfn 8 rsp hnw

private theorem stack_nw_out (e : Env) (m : Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hstackApart : ∀ p, stack e p →
      ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p) :
    ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
  intro j hj hw
  have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    unfold stack stackLow
    rw [hbound]
    change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) -
      (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
    rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
      BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  exact (hstackApart _ hst).2.2 hw

/-! ## Arithmetic & Address Helpers -/

private theorem addr_add_disp (a disp : Nat) (hfit : Fits a CONFIG_SIZE)
    (hdisp : disp + 8 ≤ CONFIG_SIZE) :
    addr a + BitVec.ofNat 64 disp = addr (a + disp) := by
  apply BitVec.eq_of_toNat_eq
  unfold Fits CONFIG_SIZE at hfit
  dsimp only [CONFIG_SIZE] at hdisp
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : disp < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + disp < 2 ^ 64)]

private theorem fits_config_field (a disp : Nat) (hfit : Fits a CONFIG_SIZE)
    (hdisp : disp + 8 ≤ CONFIG_SIZE) : Fits (a + disp) 8 := by
  unfold Fits at hfit ⊢; unfold CONFIG_SIZE at hfit hdisp; omega

private theorem rip_add (base : Val) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem toNat_ushiftRight_one (x : BitVec 64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem holdsU64_of_writeSize (mem : Mem) (m : Memory) (a v : Nat)
    (_hmem : ∀ p, mem.read p = m p) (hfit : Fits a 8) (hv : v < 2 ^ 64) :
    HoldsU64 (mem.writeSize .q (addr a) (BitVec.ofNat 64 v)).read a v := by
  refine ⟨hv, ?_⟩
  change readLE (mem.writeN (addr a) (BitVec.ofNat 64 v) 8).read a 8 = v
  rw [readLE_write8 mem a (BitVec.ofNat 64 v) hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

private theorem unchanged_of_writeSize (mem : Mem) (m : Memory) (a v : Nat)
    (hmem : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    ∀ p, ¬Within a 8 p → (mem.writeSize .q (addr a) (BitVec.ofNat 64 v)).read p = m p := by
  intro p hnw
  rw [writeSize_q_unchanged mem a _ hfit p hnw, hmem]

private theorem addr_mem_readable (a disp : Nat) (hfit : Fits a CONFIG_SIZE)
    (hdisp : disp + 8 ≤ CONFIG_SIZE) :
    ∀ p ∈ DataAccess.addresses ⟨false, addr (a + disp), 8⟩, Within a CONFIG_SIZE p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hfi := fits_config_field a disp hfit hdisp
  rw [addr_add_nat _ j (by unfold Fits at hfi; omega)]
  unfold Within Lantern.Reference.addr
  dsimp only [CONFIG_SIZE] at hdisp ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfi; omega)]
  omega

/-! ## Symbolic Trace Definition -/

def runTrace (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  if a.fork = .gloas then
    let E := churnGloasAt m a
    let C := consolidationChurnAt m a
    let D := delayAt m a
    let pfx := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
      (e.base + 19#64, g19), (e.base + 22#64, g22)]
    if 3 * E < 2 ^ 64 then
      let pfx2 := pfx ++ [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)]
      if (3 * E) * C < 2 ^ 64 then
        let pfx3 := pfx2 ++ [(e.base + 32#64, g32), (e.base + 35#64, g35), (e.base + 38#64, g38)]
        if 2 * C < 2 ^ 64 then
          let pfx4 := pfx3 ++ [(e.base + 40#64, g40), (e.base + 43#64, g43)]
          if 2 * C + 3 * E < 2 ^ 64 then
            let pfx5 := pfx4 ++ [(e.base + 45#64, g45), (e.base + 48#64, g48)]
            if 2 * C + 3 * E = 0 then
              pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]
            else
              let q := ((3 * E) * C) / (2 * C + 3 * E)
              let pfx6 := pfx5 ++ [(e.base + 50#64, g50), (e.base + 53#64, g53),
                (e.base + 56#64, g56), (e.base + 63#64, g63)]
              if D + q / 2 < 2 ^ 64 then
                pfx6 ++ [(e.base + 65#64, g65), (e.base + 68#64, g68), (e.base + 70#64, g70)]
              else
                pfx6 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]
          else
            pfx4 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]
        else
          pfx3 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]
      else
        pfx2 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]
    else
      pfx ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]
  else
    let pfx := [(e.base, p0), (e.base + 7#64, p7), (e.base + 10#64, p10), (e.base + 17#64, p17)]
    if delayAt m a + churnAt m a / 2 < 2 ^ 64 then
      pfx ++ [(e.base + 19#64, p19), (e.base + 22#64, p22), (e.base + 24#64, p24)]
    else
      pfx ++ [(e.base + 25#64, p25), (e.base + 30#64, p30)]

/-! ## Execution & Observation Proofs -/

private theorem exec_fail_tail (e : Env) (s : Cpu) (bs : ByteArray)
    (fnInstr : Nat → Option Instr) (iMov iRet : Instr) (offMov offRet : Nat)
    (hbs : offRet + 1 ≤ bs.size) (hbs_lt : bs.size < 2 ^ 64) (hoff : offMov + 5 = offRet)
    (hiMov : iMov = ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩)
    (hiRet : iRet = ⟨.ret, 1⟩)
    (hfMov : fnInstr offMov = some iMov) (hfRet : fnInstr offRet = some iRet)
    (hfetch : e.fetch = fetchAt bs fnInstr e.base)
    (hload : bytesLoaded bs e.base s.mem)
    (hlive : s.ms = none) (hrip : s.rip = e.base + BitVec.ofNat 64 offMov)
    (hrsp_can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hdf : s.flags.df = false) (hrsp_eq : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hm_eq : s.mem = e.cpu.mem) (hbound8 : e.bound = 8) :
    ∃ f, Run e.fetch s [(e.base + BitVec.ofNat 64 offMov, iMov), (e.base + BitVec.ofNat 64 offRet, iRet)] f ∧
      closes 0 [(e.base + BitVec.ofNat 64 offMov, iMov), (e.base + BitVec.ofNat 64 offRet, iRet)] = true ∧
      f.ms = none ∧ f.mem = e.cpu.mem ∧ f.flags.df = false ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rax = 4#64 ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      (∀ g, g ≠ .rax → g ≠ .rsp → f.regs.get g = s.regs.get g) ∧
      dataBytes e false (observe s [iMov, iRet]) = [] ∧
      dataBytes e true (observe s [iMov, iRet]) = [] ∧
      calls e (observe s [iMov, iRet]) = [] ∧
      stackUse e (observe s [iMov, iRet]) = 8 := by
  subst hiMov; subst hiRet
  have hmov_fit : offMov + 5 ≤ bs.size := by omega
  have hf1 : e.fetch s = some ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩ := by
    rw [hfetch]; exact fetchAt_of_loaded bs fnInstr e.base s offMov _ hload hrip hfMov hmov_fit (by omega)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩ s := ⟨_, rfl⟩
  have hst1 := step_mov_eax4 s hlive
  rw [← hs1_eq] at hst1
  obtain ⟨h1_live, h1_mem, h1_rip, h1_df, h1_rax, h1_keep⟩ := hst1
  have h1_rip' : s1.rip = e.base + BitVec.ofNat 64 offRet := by
    rw [h1_rip, hrip, rip_add, ← hoff]
  have h1_load : bytesLoaded bs e.base s1.mem := h1_mem ▸ hload
  have hf2 : e.fetch s1 = some ⟨.ret, 1⟩ := by
    rw [hfetch]; exact fetchAt_of_loaded bs fnInstr e.base s1 offRet _ h1_load h1_rip' hfRet hbs (by omega)
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h1_keep .rsp (by decide), hrsp_eq]
  have hcan' : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [h1_mem, hrsp1, hrsp_eq.symm]; exact hrsp_can
  obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step ⟨.ret, 1⟩ s1 := ⟨_, rfl⟩
  have hst2 := step_ret s1 h1_live hcan'
  rw [← hf_eq] at hst2
  obtain ⟨h2_live, h2_mem, h2_rip, h2_df, h2_rsp, h2_keep⟩ := hst2
  have hrun : Run e.fetch s [(e.base + BitVec.ofNat 64 offMov, ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩),
      (e.base + BitVec.ofNat 64 offRet, ⟨.ret, 1⟩)] f := by
    rw [← hrip, ← h1_rip']
    exact .step hlive hf1 (hs1_eq ▸ .step h1_live hf2 (hf_eq ▸ .nil f))
  have hcl : closes 0 [(e.base + BitVec.ofNat 64 offMov, ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩),
      (e.base + BitVec.ofNat 64 offRet, ⟨.ret, 1⟩)] = true := by
    simp [closes, isReturn, isCall]
  have hobs : observe s [⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩, ⟨.ret, 1⟩] =
      [(s, ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩), (s1, ⟨.ret, 1⟩)] := by
    simp only [observe, hs1_eq]
  have hret_filt := ret_accesses_filtered e s1 ⟨.ret, 1⟩ rfl (by omega) (by omega) hrsp1
  have hacc1 : accessOf ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩ s = [] := by
    simp [accessOf, dataAccesses, operandAccess]
  have hacc2 : accessOf ⟨.ret, 1⟩ s1 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, hrsp1]
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  refine ⟨f, hrun, hcl, h2_live, h2_mem.trans (h1_mem.trans hm_eq), by rw [h2_df, h1_df, hdf],
    by rw [h2_rip, h1_mem, hm_eq, hrsp1], by rw [h2_keep .rax (by decide), h1_rax],
    by rw [h2_rsp, hrsp1], fun g hg1 hg2 => by rw [h2_keep g hg2, h1_keep g hg1], ?_, ?_, ?_, ?_⟩
  · rw [hobs]
    have hsp := hret_filt.1
    rw [hacc2] at hsp
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
    unfold dataBytes accessList
    simp [hacc1, hacc2, hsp]
  · rw [hobs]; unfold dataBytes accessList; simp [hacc1, hacc2]
  · rw [hobs]; apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl
  · rw [hobs]; apply stackUse_eq_of_const e _ 8
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · dsimp only; rw [hrsp_eq]; exact h8
      · dsimp only; rw [hrsp1]; exact h8
    · simp

private theorem exec_preGloas (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfk : a.fork ≠ .gloas)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f, Run e.fetch e.cpu (runTrace e m a) f ∧
      closes 0 (runTrace e m a) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a
        (project e f (runTrace e m a)) ∧
      Returned e f ∧
      (project e f (runTrace e m a)).reads =
        (((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f (runTrace e m a)).writes =
        (if delayAt m a + churnAt m a / 2 < 2 ^ 64 then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !(decide (stack e p)) && !(decide (code e p)))
         else []) := by
  obtain ⟨v, hv_mem, hv_fk, him⟩ := hfmatch
  have hidx : decide (v.imageIdx ≠ 0) = false := by
    rw [variant_imageIdx_eq hv_mem hv_fk]; simp [hfk]
  rcases him with ⟨htext, hfetch, hload_fn, hentry, _⟩
  have hv0 : v.imageIdx = 0 := by simpa using hidx
  simp only [hv0, ↓reduceIte, variantBytes] at htext hfetch hload_fn
  obtain ⟨_, hloaded, hlive, hpc, hmem_eq, _, _, hargVals, hdf, _, _, hcan_ret, hstackApart, hdataApart, _, _, _, _⟩ := hadm
  rw [hload_fn] at hloaded
  have hrip0 : e.cpu.rip = e.base + 0#64 := by rw [hpc, hentry]
  have hrip0' : e.cpu.rip = e.base := by simpa using hrip0
  have hrdi : e.cpu.regs.get .rdi = addr a.config := hargVals 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hargVals 1 (by simp [argsList])
  rcases hent with ⟨_, hfit_cfg, _, hfit_out, _⟩
  have hQ_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0xa0#64) = BitVec.ofNat 64 (churnAt m a) := by
    rw [hrdi, show (0xa0#64 : Val) = BitVec.ofNat 64 CONFIG_CHURN_LIMIT_QUOTIENT from rfl,
      addr_add_disp a.config CONFIG_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem_eq
      (fits_config_field a.config CONFIG_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega))
  have hD_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0x80#64) = BitVec.ofNat 64 (delayAt m a) := by
    rw [hrdi, show (0x80#64 : Val) = BitVec.ofNat 64 CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY from rfl,
      addr_add_disp a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem_eq
      (fits_config_field a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega))
  have hQ_nat : (BitVec.ofNat 64 (churnAt m a)).toNat = churnAt m a := by
    unfold churnAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMinEpochsForBlockRequests.u64At_lt m _)]
  have hD_nat : (BitVec.ofNat 64 (delayAt m a)).toNat = delayAt m a := by
    unfold delayAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMinEpochsForBlockRequests.u64At_lt m _)]
  have hadd_Q : e.cpu.regs.get .rdi + 0xa0#64 = addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) := by
    rw [hrdi]; exact addr_add_disp a.config CONFIG_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hadd_D : e.cpu.regs.get .rdi + 0x80#64 = addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) := by
    rw [hrdi]; exact addr_add_disp a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  -- Step 0: p0
  have hf0 : e.fetch e.cpu = some p0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base e.cpu 0 p0 hloaded hrip0 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step p0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_mov_load .rax 0xa0#64 e.cpu hlive
  have h_hs1_eq : _ := hs1_eq; dsimp only [p0] at h_hs1_eq; rw [← h_hs1_eq] at hst1
  obtain ⟨h1_live, h1_mem, h1_rip, h1_df, _, h1_rax, h1_keep⟩ := hst1
  have h1_rip' : s1.rip = e.base + 7#64 := by rw [h1_rip, hrip0, rip_add]
  have h1_load : bytesLoaded bytes0 e.base s1.mem := h1_mem ▸ hloaded
  -- Step 1: p7
  have hf7 : e.fetch s1 = some p7 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base s1 7 p7 h1_load h1_rip' rfl (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step p7 s1 := ⟨_, rfl⟩
  have hst2 := step_shr1 s1 h1_live
  rw [← hs2_eq] at hst2
  obtain ⟨h2_live, h2_mem, h2_rip, h2_df, h2_rax, h2_keep⟩ := hst2
  have h2_rip' : s2.rip = e.base + 10#64 := by rw [h2_rip, h1_rip', rip_add]
  have h2_load : bytesLoaded bytes0 e.base s2.mem := h2_mem ▸ h1_load
  have h2_mem' : s2.mem = e.cpu.mem := h2_mem.trans h1_mem
  have h2_rdi : s2.regs.get .rdi = e.cpu.regs.get .rdi := by
    rw [h2_keep .rdi (by decide), h1_keep .rdi (by decide)]
  have h2_rsi : s2.regs.get .rsi = e.cpu.regs.get .rsi := by
    rw [h2_keep .rsi (by decide), h1_keep .rsi (by decide)]
  have h2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [h2_keep .rsp (by decide), h1_keep .rsp (by decide)]
  have h2_rax_nat : (s2.regs.get .rax).toNat = churnAt m a / 2 := by
    rw [h2_rax, toNat_ushiftRight_one, h1_rax, hQ_val, hQ_nat]
  -- Step 2: p10
  have hf10 : e.fetch s2 = some p10 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base s2 10 p10 h2_load h2_rip' rfl (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step p10 s2 := ⟨_, rfl⟩
  have hst3 := step_add_mem 0x80#64 s2 h2_live
  have h_hs3_eq : _ := hs3_eq; dsimp only [p10] at h_hs3_eq; rw [← h_hs3_eq] at hst3
  obtain ⟨h3_live, h3_mem, h3_rip, h3_df, h3_cf, h3_rax, h3_keep⟩ := hst3
  have h3_rip' : s3.rip = e.base + 17#64 := by rw [h3_rip, h2_rip', rip_add]
  have h3_load : bytesLoaded bytes0 e.base s3.mem := h3_mem ▸ h2_load
  have h3_mem' : s3.mem = e.cpu.mem := h3_mem.trans h2_mem'
  have h3_df' : s3.flags.df = false := by rw [h3_df, h2_df, h1_df, hdf]
  have h3_D : (s2.mem.readSize .q (s2.regs.get .rdi + 0x80#64)).toNat = delayAt m a := by
    rw [h2_mem', h2_rdi, hD_val, hD_nat]
  have h3_cf' : s3.flags.cf = decide (2 ^ 64 ≤ delayAt m a + churnAt m a / 2) := by
    rw [h3_cf, h2_rax_nat, h3_D, Nat.add_comm]
  have h3_rsi : s3.regs.get .rsi = addr a.out := by rw [h3_keep .rsi (by decide), h2_rsi, hrsi]
  have h3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h3_keep .rsp (by decide), h2_rsp]
  have h3_nv : ∀ g, g ∈ sysvCalleeSaved → s3.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h3_keep g hg1, h2_keep g hg1, h1_keep g hg1]
  -- Step 3: p17 (jb 6)
  have hf17 : e.fetch s3 = some p17 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base s3 17 p17 h3_load h3_rip' rfl (by rw [bytes0_size]; decide)
  have hacc0 : accessOf p0 e.cpu = [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hadd_Q]
  have hacc7 : accessOf p7 s1 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc10 : accessOf p10 s2 = [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, h2_rdi, hadd_D]
  have hacc17 : accessOf p17 s3 = [] := by simp [accessOf, dataAccesses]
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hin_cfg : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩ ++
      DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩,
      spec.readable m a p := by
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact addr_mem_readable a.config CONFIG_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega) p hp
    · exact addr_mem_readable a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega) p hp
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_out hj
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have hbound8 : e.bound = 8 := hbound.trans hsb
  unfold runTrace
  simp only [hfk, ↓reduceIte]
  by_cases hsum : delayAt m a + churnAt m a / 2 < 2 ^ 64
  · have hcf3_f : s3.flags.cf = false := by rw [h3_cf']; simp [show ¬(2 ^ 64 ≤ delayAt m a + churnAt m a / 2) by omega]
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step p17 s3 := ⟨_, rfl⟩
    have hst4 := step_jcc_fall .b 6#64 s3 h3_live (by simp [Cc.eval, hcf3_f])
    have h_hs4_eq : _ := hs4_eq; dsimp only [p17] at h_hs4_eq; rw [← h_hs4_eq] at hst4
    obtain ⟨h4_live, h4_mem, h4_rip, h4_df, h4_regs⟩ := hst4
    have h4_rip' : s4.rip = e.base + 19#64 := by rw [h4_rip, h3_rip', rip_add]
    have h4_load : bytesLoaded bytes0 e.base s4.mem := h4_mem ▸ h3_load
    -- Step 4: p19 (mov %rax, (%rsi))
    have hf19 : e.fetch s4 = some p19 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base s4 19 p19 h4_load h4_rip' rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step p19 s4 := ⟨_, rfl⟩
    have hst5 := step_store_rsi s4 h4_live
    have h_hs5_eq : _ := hs5_eq; dsimp only [p19] at h_hs5_eq; rw [← h_hs5_eq] at hst5
    obtain ⟨h5_live, h5_mem, h5_rip, h5_df, h5_keep⟩ := hst5
    have h5_rip' : s5.rip = e.base + 22#64 := by rw [h5_rip, h4_rip', rip_add]
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (delayAt m a + churnAt m a / 2) := by
      rw [h4_regs, h3_rax]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, h2_rax_nat, h3_D, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (by omega : churnAt m a / 2 + delayAt m a < 2 ^ 64)]
      omega
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by rw [h4_regs, h3_rsi]
    have h5_mem' : s5.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) := by
      rw [h5_mem, h4_mem, h3_mem', hs4_rsi, hs4_rax]
    have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
      intro q hq hc; exact hdataApart q hq (by change (q - e.base).toNat < e.textSize; rw [htext]; exact hc)
    have h5_load : bytesLoaded bytes0 e.base s5.mem := by
      rw [h5_mem']; exact mem_writeSize_preserves_loaded bytes0 e.base e.cpu.mem a.out _ hfit_out hloaded hapart_code
    -- Step 5: p22 (xor %eax, %eax)
    have hf22 : e.fetch s5 = some p22 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base s5 22 p22 h5_load h5_rip' rfl (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step p22 s5 := ⟨_, rfl⟩
    have hst6 := step_xor_eax s5 h5_live
    have h_hs6_eq : _ := hs6_eq; dsimp only [p22] at h_hs6_eq; rw [← h_hs6_eq] at hst6
    obtain ⟨h6_live, h6_mem, h6_rip, h6_df, h6_rax, h6_keep⟩ := hst6
    have h6_rip' : s6.rip = e.base + 24#64 := by rw [h6_rip, h5_rip', rip_add]
    have h6_load : bytesLoaded bytes0 e.base s6.mem := h6_mem ▸ h5_load
    -- Step 6: p24 (ret)
    have hf24 : e.fetch s6 = some p24 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAtPre e.base s6 24 p24 h6_load h6_rip' rfl (by rw [bytes0_size]; decide)
    have h6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [h6_keep .rsp (by decide), h5_keep .rsp, h4_regs, h3_rsp]
    have h6_mem' : s6.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) := by
      rw [h6_mem, h5_mem']
    have hret_mem : s6.mem.readSize .q (s6.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [h6_rsp, h6_mem']
      exact readSize_q_writeSize_stack e.cpu.mem a.out _ (e.cpu.regs.get .rsp) hfit_out (stack_nw_out e m a hbound hstackApart)
    have h6_can : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by rw [hret_mem]; exact hcan_ret
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step p24 s6 := ⟨_, rfl⟩
    have hst7 := step_ret s6 h6_live h6_can
    have h_hf_eq : _ := hf_eq; dsimp only [p24] at h_hf_eq; rw [← h_hf_eq] at hst7
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp, hf_keep⟩ := hst7
    let tr := [(e.base, p0), (e.base + 7#64, p7), (e.base + 10#64, p10), (e.base + 17#64, p17)] ++
      [(e.base + 19#64, p19), (e.base + 22#64, p22), (e.base + 24#64, p24)]
    have hrun : Run e.fetch e.cpu tr f := by
      change Run e.fetch e.cpu [(e.base, p0), (e.base + 7#64, p7), (e.base + 10#64, p10),
        (e.base + 17#64, p17), (e.base + 19#64, p19), (e.base + 22#64, p22), (e.base + 24#64, p24)] f
      rw [← h6_rip', ← h5_rip', ← h4_rip', ← h3_rip', ← h2_rip', ← h1_rip', ← hrip0']
      exact .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf10
        (hs3_eq ▸ .step h3_live hf17 (hs4_eq ▸ .step h4_live hf19
          (hs5_eq ▸ .step h5_live hf22 (hs6_eq ▸ .step h6_live hf24 (hf_eq ▸ .nil f)))))))
    have hcl : closes 0 tr = true := by dsimp only [tr]; rfl
    have hmap : tr.map Prod.snd = [p0, p7, p10, p17, p19, p22, p24] := rfl
    have hobs : observe e.cpu [p0, p7, p10, p17, p19, p22, p24] =
        [(e.cpu, p0), (s1, p7), (s2, p10), (s3, p17), (s4, p19), (s5, p22), (s6, p24)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
    have hacc19 : accessOf p19 s4 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs4_rsi]
    have hacc22 : accessOf p22 s5 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have hacc24 : accessOf p24 s6 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, h6_rsp]
    have hret_filt := ret_accesses_filtered e s6 p24 rfl (by omega) (by omega) h6_rsp
    have hreads_eq : dataBytes e false [(e.cpu, p0), (s1, p7), (s2, p10), (s3, p17), (s4, p19), (s5, p22), (s6, p24)] =
        (((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      have hsp := hret_filt.1
      rw [hacc24] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp [hacc0, hacc7, hacc10, hacc17, hacc19, hacc22, hacc24, hsp, List.filter_append]
    have hwrites_eq : dataBytes e true [(e.cpu, p0), (s1, p7), (s2, p10), (s3, p17), (s4, p19), (s5, p22), (s6, p24)] =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      unfold dataBytes accessList
      simp [hacc0, hacc7, hacc10, hacc17, hacc19, hacc22, hacc24]
    have hcalls_eq : calls e [(e.cpu, p0), (s1, p7), (s2, p10), (s3, p17), (s4, p19), (s5, p22), (s6, p24)] = [] := by
      apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstack_eq : stackUse e [(e.cpu, p0), (s1, p7), (s2, p10), (s3, p17), (s4, p19), (s5, p22), (s6, p24)] = 8 := by
      apply stackUse_eq_of_const e _ 8
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [h1_keep .rsp (by decide)]; exact h8
        · dsimp only; rw [h2_rsp]; exact h8
        · dsimp only; rw [h3_rsp]; exact h8
        · dsimp only; rw [h4_regs, h3_rsp]; exact h8
        · dsimp only; rw [h5_keep .rsp, h4_regs, h3_rsp]; exact h8
        · dsimp only; rw [h6_rsp]; exact h8
      · simp
    have hspec_ok : specVal m a = some (delayAt m a + churnAt m a / 2) := by
      simp [specVal, hfk, preGloasSpec, hsum]
    simp only [hsum, ↓reduceIte]
    have hmap_ex : List.map Prod.snd ([(e.base, p0), (e.base + 7#64, p7), (e.base + 10#64, p10), (e.base + 17#64, p17)] ++
        [(e.base + 19#64, p19), (e.base + 22#64, p22), (e.base + 24#64, p24)]) = [p0, p7, p10, p17, p19, p22, p24] := rfl
    refine ⟨f, hrun, hcl, ?_, ?_, by dsimp only [project]; rw [hmap_ex, hobs]; exact hreads_eq, by dsimp only [project]; rw [hmap_ex, hobs]; exact hwrites_eq⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ok]
        dsimp only [project]
        refine ⟨?_, ?_⟩
        · rw [hf_keep .rax (by decide), h6_rax]; rfl
        · rw [hf_mem, h6_mem']
          exact holdsU64_of_writeSize e.cpu.mem m a.out _ hmem_eq hfit_out hsum
      · intro p hp
        dsimp only [project] at hp; rw [hmap_ex, hobs, hwrites_eq, List.mem_filter] at hp
        exact Or.inl (hin_o p hp.1)
      · intro p hp
        dsimp only [project] at hp; rw [hmap_ex, hobs, hreads_eq, List.mem_filter] at hp
        exact Or.inl (hin_cfg p hp.1)
      · intro p hnw _ _
        dsimp only [project]
        rw [hf_mem, h6_mem']
        exact unchanged_of_writeSize e.cpu.mem m a.out _ hmem_eq hfit_out p hnw
      · intro hne; exfalso; apply hne; dsimp only [project]; rw [hf_keep .rax (by decide), h6_rax]; rfl
      · intro _; rfl
      · intro c hc; dsimp only [project] at hc; rw [hmap_ex, hobs, hcalls_eq] at hc; cases hc
      · dsimp only [project]; rw [hmap_ex, hobs, hstack_eq]; exact Nat.le_refl _
      · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
      · rfl
    · refine ⟨by rw [hf_rip, hret_mem], by rw [hf_rsp, h6_rsp], ?_, by rw [hf_df, h6_df, h5_df, h4_df, h3_df']⟩
      intro g hg
      have hg1 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hf_keep g hg1, h6_keep g hg2, h5_keep g, h4_regs, h3_nv g hg]
  · have hcf3_t : s3.flags.cf = true := by rw [h3_cf']; simp [show 2 ^ 64 ≤ delayAt m a + churnAt m a / 2 by omega]
    have hcan25 : canonical (e.base + 25#64) = true := bytesLoaded_canonical_at hloaded 25 (by rw [bytes0_size]; omega)
    have hcan_t : canonical (s3.rip + 2#64 + 6#64) = true := by
      rw [h3_rip', rip_add, rip_add]; exact hcan25
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step p17 s3 := ⟨_, rfl⟩
    have hst4 := step_jcc_taken .b 6#64 s3 h3_live (by simp [Cc.eval, hcf3_t]) hcan_t
    have h_hs4_eq : _ := hs4_eq; dsimp only [p17] at h_hs4_eq; rw [← h_hs4_eq] at hst4
    obtain ⟨h4_live, h4_mem, h4_rip, h4_df, h4_regs⟩ := hst4
    have h4_rip' : s4.rip = e.base + 25#64 := by rw [h4_rip, h3_rip', rip_add, rip_add]
    have h4_load : bytesLoaded bytes0 e.base s4.mem := h4_mem ▸ h3_load
    have h4_mem' : s4.mem = e.cpu.mem := h4_mem.trans h3_mem'
    have h4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h4_regs, h3_rsp]
    have h4_df' : s4.flags.df = false := by rw [h4_df, h3_df']
    obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
        ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
      exec_fail_tail e s4 bytes0 instrAtPre p25 p30 25 30 (by rw [bytes0_size]; omega) (by rw [bytes0_size]; omega) rfl
        rfl rfl rfl rfl hfetch h4_load h4_live h4_rip' (by rw [h4_mem', h4_rsp]; exact hcan_ret)
        h4_df' h4_rsp h4_mem' hbound8
    let tr := [(e.base, p0), (e.base + 7#64, p7), (e.base + 10#64, p10), (e.base + 17#64, p17)] ++
      [(e.base + 25#64, p25), (e.base + 30#64, p30)]
    have hrun : Run e.fetch e.cpu tr f := by
      have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, p0), (s1.rip, p7), (s2.rip, p10),
          (s3.rip, p17)] ++ [(e.base + 25#64, p25), (e.base + 30#64, p30)]) f :=
        .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf10
          (hs3_eq ▸ .step h3_live hf17 (by rw [← hs4_eq]; exact hrun_tail))))
      rw [hrip0', h1_rip', h2_rip', h3_rip'] at hrun0
      exact hrun0
    have hcl : closes 0 tr = true := by dsimp only [tr]; rfl
    have hmap : tr.map Prod.snd = [p0, p7, p10, p17] ++ [p25, p30] := rfl
    have hobs : observe e.cpu ([p0, p7, p10, p17] ++ [p25, p30]) =
        [(e.cpu, p0), (s1, p7), (s2, p10), (s3, p17)] ++ observe s4 [p25, p30] := by
      simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq]; rfl
    have hreads_eq : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [hmap, hobs, dataBytes_append, ht_reads, List.append_nil]
      unfold dataBytes accessList
      simp [hacc0, hacc7, hacc10, hacc17, List.filter_append]
    have hwrites_eq : dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hmap, hobs, dataBytes_append, ht_writes, List.append_nil]
      unfold dataBytes accessList
      simp [hacc0, hacc7, hacc10, hacc17]
    have hcalls_eq : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hmap, hobs, calls_append, ht_calls, List.append_nil]
      apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    have hstack_eq : stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
      rw [hmap, hobs]
      apply stackUse_eq_of_const e _ 8
      · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl) | hx
        · exact h8
        · dsimp only; rw [h1_keep .rsp (by decide)]; exact h8
        · dsimp only; rw [h2_rsp]; exact h8
        · dsimp only; rw [h3_rsp]; exact h8
        · have hx_len : stackUse e (observe s4 [p25, p30]) = 8 := ht_stack
          -- observe s4 [p25, p30] has rsp = e.cpu.regs.get .rsp
          have hobs_tail : observe s4 [p25, p30] = [(s4, p25), (X86.step p25 s4, p30)] := rfl
          rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
          rcases hx with rfl | rfl
          · dsimp only; rw [h4_rsp]; exact h8
          · dsimp only
            have hsp_m : (X86.step p25 s4).regs.get .rsp = s4.regs.get .rsp :=
              (step_mov_eax4 s4 h4_live).2.2.2.2.2 .rsp (by decide)
            rw [hsp_m, h4_rsp]; exact h8
      · simp
    have hspec_ov : specVal m a = none := by simp [specVal, hfk, preGloasSpec, hsum]
    simp only [hsum, ↓reduceIte]
    have htr_eq : tr = [(e.base, p0), (e.base + 7#64, p7), (e.base + 10#64, p10), (e.base + 17#64, p17)] ++
        [(e.base + 25#64, p25), (e.base + 30#64, p30)] := rfl
    refine ⟨f, hrun, hcl, ?_, ?_, by dsimp only [project]; rw [← htr_eq]; exact hreads_eq, by dsimp only [project]; rw [← htr_eq]; exact hwrites_eq⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
      · intro p hp; dsimp only [project] at hp; rw [← htr_eq, hwrites_eq] at hp; cases hp
      · intro p hp; dsimp only [project] at hp; rw [← htr_eq, hreads_eq, List.mem_filter] at hp; exact Or.inl (hin_cfg p hp.1)
      · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
      · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
      · intro _; rfl
      · intro c hc; dsimp only [project] at hc; rw [← htr_eq, hcalls_eq] at hc; cases hc
      · dsimp only [project]; rw [← htr_eq, hstack_eq]; exact Nat.le_refl _
      · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
      · rfl
    · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
      intro g hg
      have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hf_keep g hg1 hg2, h4_regs, h3_nv g hg]

set_option maxHeartbeats 1200000 in
private theorem exec_gloas (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfk : a.fork = .gloas)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f, Run e.fetch e.cpu (runTrace e m a) f ∧
      closes 0 (runTrace e m a) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a
        (project e f (runTrace e m a)) ∧
      Returned e f ∧
      (project e f (runTrace e m a)).reads =
        (let E := churnGloasAt m a
        let C := consolidationChurnAt m a
        let baseReads :=
          DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
          DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩
        let reads :=
          if 3 * E < 2 ^ 64 ∧ (3 * E) * C < 2 ^ 64 ∧ 2 * C < 2 ^ 64 ∧
             2 * C + 3 * E < 2 ^ 64 ∧ 2 * C + 3 * E ≠ 0 then
            baseReads ++ DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩
          else baseReads
        reads.filter fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f (runTrace e m a)).writes =
        (match specVal m a with
         | some _ => (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
             fun p => !(decide (stack e p)) && !(decide (code e p))
         | none => []) := by
  obtain ⟨v, hv_mem, hv_fk, him⟩ := hfmatch
  have hidx : decide (v.imageIdx ≠ 0) = true := by
    rw [variant_imageIdx_eq hv_mem hv_fk, hfk]; rfl
  rcases him with ⟨htext, hfetch, hload_fn, hentry, _⟩
  have hv_ne0 : v.imageIdx ≠ 0 := by simpa using hidx
  simp only [hidx, hv_ne0, ↓reduceIte, variantBytes] at htext hfetch hload_fn
  obtain ⟨_, hloaded, hlive, hpc, hmem_eq, _, _, hargVals, hdf, _, _, hcan_ret, hstackApart, hdataApart, _, _, _, _⟩ := hadm
  rw [hload_fn] at hloaded
  have hrip0 : e.cpu.rip = e.base + 0#64 := by rw [hpc, hentry]
  have hrip0' : e.cpu.rip = e.base := by simpa using hrip0
  have hrdi : e.cpu.regs.get .rdi = addr a.config := hargVals 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hargVals 1 (by simp [argsList])
  rcases hent with ⟨_, hfit_cfg, _, hfit_out, _⟩
  have hadd_E : e.cpu.regs.get .rdi + 0x558#64 = addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) := by
    rw [hrdi]; exact addr_add_disp a.config CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega)
  have hadd_C : e.cpu.regs.get .rdi + 0x560#64 = addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) := by
    rw [hrdi]; exact addr_add_disp a.config CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hadd_D : e.cpu.regs.get .rdi + 0x80#64 = addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) := by
    rw [hrdi]; exact addr_add_disp a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hE_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0x558#64) = BitVec.ofNat 64 (churnGloasAt m a) := by
    rw [hadd_E]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem_eq
      (fits_config_field a.config CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega))
  have hC_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0x560#64) = BitVec.ofNat 64 (consolidationChurnAt m a) := by
    rw [hadd_C]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem_eq
      (fits_config_field a.config CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega))
  have hD_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 0x80#64) = BitVec.ofNat 64 (delayAt m a) := by
    rw [hadd_D]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem_eq
      (fits_config_field a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega))
  have hE_nat : (BitVec.ofNat 64 (churnGloasAt m a)).toNat = churnGloasAt m a := by
    unfold churnGloasAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMinEpochsForBlockRequests.u64At_lt m _)]
  have hC_nat : (BitVec.ofNat 64 (consolidationChurnAt m a)).toNat = consolidationChurnAt m a := by
    unfold consolidationChurnAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMinEpochsForBlockRequests.u64At_lt m _)]
  have hD_nat : (BitVec.ofNat 64 (delayAt m a)).toNat = delayAt m a := by
    unfold delayAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMinEpochsForBlockRequests.u64At_lt m _)]
  have hcan71 : canonical (e.base + 71#64) = true := bytesLoaded_canonical_at hloaded 71 (by rw [bytes1_size]; omega)
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have hbound8 : e.bound = 8 := hbound.trans hsb
  have hin_EC : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
      DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩,
      spec.readable m a p := by
    intro p hp; rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact addr_mem_readable a.config CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS hfit_cfg (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega) p hp
    · exact addr_mem_readable a.config CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT hfit_cfg (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega) p hp
  have hin_D : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩,
      spec.readable m a p :=
    addr_mem_readable a.config CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY hfit_cfg (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_out hj
  -- Steps 0..3: g0, g7, g14, g19
  have hf0 : e.fetch e.cpu = some g0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base e.cpu 0 g0 hloaded hrip0 rfl (by rw [bytes1_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step g0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_mov_load .rax 0x558#64 e.cpu hlive; have h_hs1_eq : _ := hs1_eq; dsimp only [g0] at h_hs1_eq; rw [← h_hs1_eq] at hst1
  obtain ⟨h1_live, h1_mem, h1_rip, h1_df, _, h1_rax, h1_keep⟩ := hst1
  have h1_rip' : s1.rip = e.base + 7#64 := by rw [h1_rip, hrip0, rip_add]
  have h1_load : bytesLoaded bytes1 e.base s1.mem := h1_mem ▸ hloaded
  have hf7 : e.fetch s1 = some g7 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s1 7 g7 h1_load h1_rip' rfl (by rw [bytes1_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step g7 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_load .r9 0x560#64 s1 h1_live; have h_hs2_eq : _ := hs2_eq; dsimp only [g7] at h_hs2_eq; rw [← h_hs2_eq] at hst2
  obtain ⟨h2_live, h2_mem, h2_rip, h2_df, _, h2_r9, h2_keep⟩ := hst2
  have h2_rip' : s2.rip = e.base + 14#64 := by rw [h2_rip, h1_rip', rip_add]
  have h2_load : bytesLoaded bytes1 e.base s2.mem := h2_mem ▸ h1_load
  have hf14 : e.fetch s2 = some g14 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s2 14 g14 h2_load h2_rip' rfl (by rw [bytes1_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step g14 s2 := ⟨_, rfl⟩
  have hst3 := step_mov_imm3 s2 h2_live; rw [← hs3_eq] at hst3
  obtain ⟨h3_live, h3_mem, h3_rip, h3_df, h3_rcx, h3_keep⟩ := hst3
  have h3_rip' : s3.rip = e.base + 19#64 := by rw [h3_rip, h2_rip', rip_add]
  have h3_load : bytesLoaded bytes1 e.base s3.mem := h3_mem ▸ h2_load
  have hf19 : e.fetch s3 = some g19 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s3 19 g19 h3_load h3_rip' rfl (by rw [bytes1_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step g19 s3 := ⟨_, rfl⟩
  have hst4 := step_mul_reg .rcx s3 h3_live; have h_hs4_eq : _ := hs4_eq; dsimp only [g19] at h_hs4_eq; rw [← h_hs4_eq] at hst4
  obtain ⟨h4_live, h4_mem, h4_rip, h4_df, h4_cf, h4_rax, h4_rdx, h4_keep⟩ := hst4
  have h4_rip' : s4.rip = e.base + 22#64 := by rw [h4_rip, h3_rip', rip_add]
  have h4_load : bytesLoaded bytes1 e.base s4.mem := h4_mem ▸ h3_load
  have h1_rdi : s1.regs.get .rdi = e.cpu.regs.get .rdi := h1_keep .rdi (by decide)
  have h1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := h1_keep .rsp (by decide)
  have h2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h2_keep .rsp (by decide), h1_rsp]
  have h3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h3_keep .rsp (by decide), h2_rsp]
  have h4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h4_keep .rsp (by decide) (by decide), h3_rsp]
  have h4_mem' : s4.mem = e.cpu.mem := h4_mem.trans (h3_mem.trans (h2_mem.trans h1_mem))
  have h4_df' : s4.flags.df = false := by rw [h4_df, h3_df, h2_df, h1_df, hdf]
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (churnGloasAt m a) := by
    rw [h3_keep .rax (by decide), h2_keep .rax (by decide), h1_rax, hE_val]
  have h4_cf' : s4.flags.cf = decide (2 ^ 64 ≤ 3 * churnGloasAt m a) := by
    rw [h4_cf, mulOverflow_iff, hs3_rax, h3_rcx, hE_nat, show (3#64 : Val).toNat = 3 from rfl, Nat.mul_comm]
  have h4_nv : ∀ g, g ∈ sysvCalleeSaved → s4.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg2 : g ≠ .rdx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg3 : g ≠ .rcx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg4 : g ≠ .r9 := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h4_keep g hg1 hg2, h3_keep g hg3, h2_keep g hg4, h1_keep g hg1]
  have h4_rdi : s4.regs.get .rdi = e.cpu.regs.get .rdi := by
    rw [h4_keep .rdi (by decide) (by decide), h3_keep .rdi (by decide), h2_keep .rdi (by decide), h1_rdi]
  have h4_rsi : s4.regs.get .rsi = e.cpu.regs.get .rsi := by
    rw [h4_keep .rsi (by decide) (by decide), h3_keep .rsi (by decide), h2_keep .rsi (by decide), h1_keep .rsi (by decide)]
  have h4_r9 : s4.regs.get .r9 = BitVec.ofNat 64 (consolidationChurnAt m a) := by
    rw [h4_keep .r9 (by decide) (by decide), h3_keep .r9 (by decide), h2_r9, h1_mem, h1_rdi, hC_val]
  have hacc0 : accessOf g0 e.cpu = [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hadd_E]
  have hacc7 : accessOf g7 s1 = [⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, h1_rdi, hadd_C]
  have hacc14 : accessOf g14 s2 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc19 : accessOf g19 s3 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc22 : accessOf g22 s4 = [] := by simp [accessOf, dataAccesses]
  have hf22 : e.fetch s4 = some g22 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s4 22 g22 h4_load h4_rip' rfl (by rw [bytes1_size]; decide)
  unfold runTrace
  simp only [hfk, ↓reduceIte]
  by_cases hc1 : 3 * churnGloasAt m a < 2 ^ 64
  · have hcf4_f : s4.flags.cf = false := by rw [h4_cf']; simp [show ¬(2 ^ 64 ≤ 3 * churnGloasAt m a) by omega]
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step g22 s4 := ⟨_, rfl⟩
    have hst5 := step_jcc_fall .b 0x2f#64 s4 h4_live (by simp [Cc.eval, hcf4_f]); have h_hs5_eq : _ := hs5_eq; dsimp only [g22] at h_hs5_eq; rw [← h_hs5_eq] at hst5
    obtain ⟨h5_live, h5_mem, h5_rip, h5_df, h5_regs⟩ := hst5
    have h5_rip' : s5.rip = e.base + 24#64 := by rw [h5_rip, h4_rip', rip_add]
    have h5_load : bytesLoaded bytes1 e.base s5.mem := h5_mem ▸ h4_load
    have hf24 : e.fetch s5 = some g24 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s5 24 g24 h5_load h5_rip' rfl (by rw [bytes1_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step g24 s5 := ⟨_, rfl⟩
    have hst6 := step_mov_reg .r8 .rax s5 h5_live; have h_hs6_eq : _ := hs6_eq; dsimp only [g24] at h_hs6_eq; rw [← h_hs6_eq] at hst6
    obtain ⟨h6_live, h6_mem, h6_rip, h6_df, _, h6_r8, h6_keep⟩ := hst6
    have h6_rip' : s6.rip = e.base + 27#64 := by rw [h6_rip, h5_rip', rip_add]
    have h6_load : bytesLoaded bytes1 e.base s6.mem := h6_mem ▸ h5_load
    have hf27 : e.fetch s6 = some g27 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s6 27 g27 h6_load h6_rip' rfl (by rw [bytes1_size]; decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step g27 s6 := ⟨_, rfl⟩
    have hst7 := step_mul_reg .r9 s6 h6_live; have h_hs7_eq : _ := hs7_eq; dsimp only [g27] at h_hs7_eq; rw [← h_hs7_eq] at hst7
    obtain ⟨h7_live, h7_mem, h7_rip, h7_df, h7_cf, h7_rax, h7_rdx, h7_keep⟩ := hst7
    have h7_rip' : s7.rip = e.base + 30#64 := by rw [h7_rip, h6_rip', rip_add]
    have h7_load : bytesLoaded bytes1 e.base s7.mem := h7_mem ▸ h6_load
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (3 * churnGloasAt m a) := by
      rw [h4_rax, mulPair_fst, hs3_rax, h3_rcx, hE_nat, show (3#64 : Val).toNat = 3 from rfl, Nat.mul_comm]
    have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (3 * churnGloasAt m a) := by
      rw [h6_keep .rax (by decide), h5_regs, hs4_rax]
    have hs6_r9 : s6.regs.get .r9 = BitVec.ofNat 64 (consolidationChurnAt m a) := by
      rw [h6_keep .r9 (by decide), h5_regs, h4_r9]
    have h3E_nat : (BitVec.ofNat 64 (3 * churnGloasAt m a)).toNat = 3 * churnGloasAt m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1]
    have h7_cf' : s7.flags.cf = decide (2 ^ 64 ≤ (3 * churnGloasAt m a) * consolidationChurnAt m a) := by
      rw [h7_cf, mulOverflow_iff, hs6_rax, hs6_r9, h3E_nat, hC_nat]
    have h5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h5_regs, h4_rsp]
    have h6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h6_keep .rsp (by decide), h5_rsp]
    have h7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h7_keep .rsp (by decide) (by decide), h6_rsp]
    have h7_mem' : s7.mem = e.cpu.mem := h7_mem.trans (h6_mem.trans (h5_mem.trans h4_mem'))
    have h7_df' : s7.flags.df = false := by rw [h7_df, h6_df, h5_df, h4_df']
    have h7_nv : ∀ g, g ∈ sysvCalleeSaved → s7.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rdx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg3 : g ≠ .r8 := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h7_keep g hg1 hg2, h6_keep g hg3, h5_regs, h4_nv g hg]
    have h7_rdi : s7.regs.get .rdi = e.cpu.regs.get .rdi := by
      rw [h7_keep .rdi (by decide) (by decide), h6_keep .rdi (by decide), h5_regs, h4_rdi]
    have h7_rsi : s7.regs.get .rsi = e.cpu.regs.get .rsi := by
      rw [h7_keep .rsi (by decide) (by decide), h6_keep .rsi (by decide), h5_regs, h4_rsi]
    have h7_r8 : s7.regs.get .r8 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by
      rw [h7_keep .r8 (by decide) (by decide), h6_r8, h5_regs, hs4_rax]
    have h7_r9 : s7.regs.get .r9 = BitVec.ofNat 64 (consolidationChurnAt m a) := by
      rw [h7_keep .r9 (by decide) (by decide), hs6_r9]
    have hacc24 : accessOf g24 s5 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have hacc27 : accessOf g27 s6 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have hacc30 : accessOf g30 s7 = [] := by simp [accessOf, dataAccesses]
    have hf30 : e.fetch s7 = some g30 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s7 30 g30 h7_load h7_rip' rfl (by rw [bytes1_size]; decide)
    by_cases hc2 : (3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64
    · have hcf7_f : s7.flags.cf = false := by
        rw [h7_cf']; simp [show ¬(2 ^ 64 ≤ (3 * churnGloasAt m a) * consolidationChurnAt m a) by omega]
      obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step g30 s7 := ⟨_, rfl⟩
      have hst8 := step_jcc_fall .b 0x27#64 s7 h7_live (by simp [Cc.eval, hcf7_f]); have h_hs8_eq : _ := hs8_eq; dsimp only [g30] at h_hs8_eq; rw [← h_hs8_eq] at hst8
      obtain ⟨h8_live, h8_mem, h8_rip, h8_df, h8_regs⟩ := hst8
      have h8_rip' : s8.rip = e.base + 32#64 := by rw [h8_rip, h7_rip', rip_add]
      have h8_load : bytesLoaded bytes1 e.base s8.mem := h8_mem ▸ h7_load
      have hf32 : e.fetch s8 = some g32 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s8 32 g32 h8_load h8_rip' rfl (by rw [bytes1_size]; decide)
      obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step g32 s8 := ⟨_, rfl⟩
      have hst9 := step_mov_reg .rcx .r9 s8 h8_live; have h_hs9_eq : _ := hs9_eq; dsimp only [g32] at h_hs9_eq; rw [← h_hs9_eq] at hst9
      obtain ⟨h9_live, h9_mem, h9_rip, h9_df, _, h9_rcx, h9_keep⟩ := hst9
      have h9_rip' : s9.rip = e.base + 35#64 := by rw [h9_rip, h8_rip', rip_add]
      have h9_load : bytesLoaded bytes1 e.base s9.mem := h9_mem ▸ h8_load
      have hf35 : e.fetch s9 = some g35 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s9 35 g35 h9_load h9_rip' rfl (by rw [bytes1_size]; decide)
      obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step g35 s9 := ⟨_, rfl⟩
      have hst10 := step_add_reg .rcx .r9 s9 h9_live; have h_hs10_eq : _ := hs10_eq; dsimp only [g35] at h_hs10_eq; rw [← h_hs10_eq] at hst10
      obtain ⟨h10_live, h10_mem, h10_rip, h10_df, h10_cf, h10_rcx, h10_keep⟩ := hst10
      have h10_rip' : s10.rip = e.base + 38#64 := by rw [h10_rip, h9_rip', rip_add]
      have h10_load : bytesLoaded bytes1 e.base s10.mem := h10_mem ▸ h9_load
      have hs9_rcx : s9.regs.get .rcx = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [h9_rcx, h8_regs, h7_r9]
      have hs9_r9 : s9.regs.get .r9 = BitVec.ofNat 64 (consolidationChurnAt m a) := by rw [h9_keep .r9 (by decide), h8_regs, h7_r9]
      have h10_cf' : s10.flags.cf = decide (2 ^ 64 ≤ 2 * consolidationChurnAt m a) := by
        rw [h10_cf, hs9_rcx, hs9_r9, hC_nat, show consolidationChurnAt m a + consolidationChurnAt m a = 2 * consolidationChurnAt m a by omega]
      have h8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h8_regs, h7_rsp]
      have h9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h9_keep .rsp (by decide), h8_rsp]
      have h10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h10_keep .rsp (by decide), h9_rsp]
      have h10_mem' : s10.mem = e.cpu.mem := h10_mem.trans (h9_mem.trans (h8_mem.trans h7_mem'))
      have h10_df' : s10.flags.df = false := by rw [h10_df, h9_df, h8_df, h7_df']
      have h10_nv : ∀ g, g ∈ sysvCalleeSaved → s10.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hg1 : g ≠ .rcx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h10_keep g hg1, h9_keep g hg1, h8_regs, h7_nv g hg]
      have h10_rdi : s10.regs.get .rdi = e.cpu.regs.get .rdi := by
        rw [h10_keep .rdi (by decide), h9_keep .rdi (by decide), h8_regs, h7_rdi]
      have h10_rsi : s10.regs.get .rsi = e.cpu.regs.get .rsi := by
        rw [h10_keep .rsi (by decide), h9_keep .rsi (by decide), h8_regs, h7_rsi]
      have h10_rax : s10.regs.get .rax = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
        rw [h10_keep .rax (by decide), h9_keep .rax (by decide), h8_regs, h7_rax, mulPair_fst, hs6_rax, hs6_r9, h3E_nat, hC_nat]
      have h10_rdx : s10.regs.get .rdx = 0#64 := by
        rw [h10_keep .rdx (by decide), h9_keep .rdx (by decide), h8_regs, h7_rdx,
          mulPair_snd _ _ (by rw [hs6_rax, hs6_r9, h3E_nat, hC_nat]; exact hc2)]
      have h10_r8 : s10.regs.get .r8 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by
        rw [h10_keep .r8 (by decide), h9_keep .r8 (by decide), h8_regs, h7_r8]
      have hacc32 : accessOf g32 s8 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hacc35 : accessOf g35 s9 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hacc38 : accessOf g38 s10 = [] := by simp [accessOf, dataAccesses]
      have hf38 : e.fetch s10 = some g38 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s10 38 g38 h10_load h10_rip' rfl (by rw [bytes1_size]; decide)
      by_cases hc3 : 2 * consolidationChurnAt m a < 2 ^ 64
      · have hcf10_f : s10.flags.cf = false := by
          rw [h10_cf']; simp [show ¬(2 ^ 64 ≤ 2 * consolidationChurnAt m a) by omega]
        obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step g38 s10 := ⟨_, rfl⟩
        have hst11 := step_jcc_fall .b 0x1f#64 s10 h10_live (by simp [Cc.eval, hcf10_f]); have h_hs11_eq : _ := hs11_eq; dsimp only [g38] at h_hs11_eq; rw [← h_hs11_eq] at hst11
        obtain ⟨h11_live, h11_mem, h11_rip, h11_df, h11_regs⟩ := hst11
        have h11_rip' : s11.rip = e.base + 40#64 := by rw [h11_rip, h10_rip', rip_add]
        have h11_load : bytesLoaded bytes1 e.base s11.mem := h11_mem ▸ h10_load
        have hf40 : e.fetch s11 = some g40 := by
          rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s11 40 g40 h11_load h11_rip' rfl (by rw [bytes1_size]; decide)
        obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step g40 s11 := ⟨_, rfl⟩
        have hst12 := step_add_reg .rcx .r8 s11 h11_live; have h_hs12_eq : _ := hs12_eq; dsimp only [g40] at h_hs12_eq; rw [← h_hs12_eq] at hst12
        obtain ⟨h12_live, h12_mem, h12_rip, h12_df, h12_cf, h12_rcx, h12_keep⟩ := hst12
        have h12_rip' : s12.rip = e.base + 43#64 := by rw [h12_rip, h11_rip', rip_add]
        have h12_load : bytesLoaded bytes1 e.base s12.mem := h12_mem ▸ h11_load
        have hs11_rcx : s11.regs.get .rcx = BitVec.ofNat 64 (2 * consolidationChurnAt m a) := by
          rw [h11_regs, h10_rcx, hs9_rcx, hs9_r9]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hC_nat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : consolidationChurnAt m a + consolidationChurnAt m a < 2 ^ 64),
            Nat.mod_eq_of_lt hc3]
          omega
        have hs11_r8 : s11.regs.get .r8 = BitVec.ofNat 64 (3 * churnGloasAt m a) := by rw [h11_regs, h10_r8]
        have h2C_nat : (BitVec.ofNat 64 (2 * consolidationChurnAt m a)).toNat = 2 * consolidationChurnAt m a := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc3]
        have h12_cf' : s12.flags.cf = decide (2 ^ 64 ≤ 2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
          rw [h12_cf, hs11_rcx, hs11_r8, h2C_nat, h3E_nat]
        have h11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h11_regs, h10_rsp]
        have h12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h12_keep .rsp (by decide), h11_rsp]
        have h12_mem' : s12.mem = e.cpu.mem := h12_mem.trans (h11_mem.trans h10_mem')
        have h12_df' : s12.flags.df = false := by rw [h12_df, h11_df, h10_df']
        have h12_nv : ∀ g, g ∈ sysvCalleeSaved → s12.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hg1 : g ≠ .rcx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [h12_keep g hg1, h11_regs, h10_nv g hg]
        have h12_rdi : s12.regs.get .rdi = e.cpu.regs.get .rdi := by rw [h12_keep .rdi (by decide), h11_regs, h10_rdi]
        have h12_rsi : s12.regs.get .rsi = e.cpu.regs.get .rsi := by rw [h12_keep .rsi (by decide), h11_regs, h10_rsi]
        have h12_rax : s12.regs.get .rax = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
          rw [h12_keep .rax (by decide), h11_regs, h10_rax]
        have h12_rdx : s12.regs.get .rdx = 0#64 := by rw [h12_keep .rdx (by decide), h11_regs, h10_rdx]
        have hacc40 : accessOf g40 s11 = [] := by simp [accessOf, dataAccesses, operandAccess]
        have hacc43 : accessOf g43 s12 = [] := by simp [accessOf, dataAccesses]
        have hf43 : e.fetch s12 = some g43 := by
          rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s12 43 g43 h12_load h12_rip' rfl (by rw [bytes1_size]; decide)
        by_cases hc4 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64
        · have hcf12_f : s12.flags.cf = false := by
            rw [h12_cf']; simp [show ¬(2 ^ 64 ≤ 2 * consolidationChurnAt m a + 3 * churnGloasAt m a) by omega]
          obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Cpu, s13 = X86.step g43 s12 := ⟨_, rfl⟩
          have hst13 := step_jcc_fall .b 0x1a#64 s12 h12_live (by simp [Cc.eval, hcf12_f]); have h_hs13_eq : _ := hs13_eq; dsimp only [g43] at h_hs13_eq; rw [← h_hs13_eq] at hst13
          obtain ⟨h13_live, h13_mem, h13_rip, h13_df, h13_regs⟩ := hst13
          have h13_rip' : s13.rip = e.base + 45#64 := by rw [h13_rip, h12_rip', rip_add]
          have h13_load : bytesLoaded bytes1 e.base s13.mem := h13_mem ▸ h12_load
          have hf45 : e.fetch s13 = some g45 := by
            rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s13 45 g45 h13_load h13_rip' rfl (by rw [bytes1_size]; decide)
          obtain ⟨s14, hs14_eq⟩ : ∃ s14 : Cpu, s14 = X86.step g45 s13 := ⟨_, rfl⟩
          have hst14 := step_test_rcx s13 h13_live; rw [← hs14_eq] at hst14
          obtain ⟨h14_live, h14_mem, h14_rip, h14_df, h14_zf, h14_keep⟩ := hst14
          have h14_rip' : s14.rip = e.base + 48#64 := by rw [h14_rip, h13_rip', rip_add]
          have h14_load : bytesLoaded bytes1 e.base s14.mem := h14_mem ▸ h13_load
          have hs13_rcx : s13.regs.get .rcx = BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
            rw [h13_regs, h12_rcx, hs11_rcx, hs11_r8]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, h2C_nat, h3E_nat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hc4]
          have hs14_rcx : s14.regs.get .rcx = BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
            rw [h14_keep .rcx, hs13_rcx]
          have h14_zf' : s14.flags.zf = decide (2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0) := by
            rw [h14_zf, hs13_rcx]
            by_cases h0 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0
            · simp [h0]
            · have hne : BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) ≠ 0#64 := by
                intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc4] at this; exact h0 this
              simp [hne]; omega
          have h13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h13_regs, h12_rsp]
          have h14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h14_keep .rsp, h13_rsp]
          have h14_mem' : s14.mem = e.cpu.mem := h14_mem.trans (h13_mem.trans h12_mem')
          have h14_df' : s14.flags.df = false := by rw [h14_df, h13_df, h12_df']
          have h14_nv : ∀ g, g ∈ sysvCalleeSaved → s14.regs.get g = e.cpu.regs.get g := by
            intro g hg; rw [h14_keep g, h13_regs, h12_nv g hg]
          have h14_rdi : s14.regs.get .rdi = e.cpu.regs.get .rdi := by rw [h14_keep .rdi, h13_regs, h12_rdi]
          have h14_rsi : s14.regs.get .rsi = e.cpu.regs.get .rsi := by rw [h14_keep .rsi, h13_regs, h12_rsi]
          have h14_rax : s14.regs.get .rax = BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a) := by
            rw [h14_keep .rax, h13_regs, h12_rax]
          have h14_rdx : s14.regs.get .rdx = 0#64 := by rw [h14_keep .rdx, h13_regs, h12_rdx]
          have hacc45 : accessOf g45 s13 = [] := by simp [accessOf, dataAccesses, operandAccess]
          have hacc48 : accessOf g48 s14 = [] := by simp [accessOf, dataAccesses]
          have hf48 : e.fetch s14 = some g48 := by
            rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s14 48 g48 h14_load h14_rip' rfl (by rw [bytes1_size]; decide)
          by_cases hc5 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0
          · have hzf14_t : s14.flags.zf = true := by rw [h14_zf']; simp [hc5]
            have hcan_t : canonical (s14.rip + 2#64 + 0x15#64) = true := by rw [h14_rip', rip_add, rip_add]; exact hcan71
            obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Cpu, s15 = X86.step g48 s14 := ⟨_, rfl⟩
            have hst15 := step_jcc_taken .e 0x15#64 s14 h14_live (by simp [Cc.eval, hzf14_t]) hcan_t; have h_hs15_eq : _ := hs15_eq; dsimp only [g48] at h_hs15_eq; rw [← h_hs15_eq] at hst15
            obtain ⟨h15_live, h15_mem, h15_rip, h15_df, h15_regs⟩ := hst15
            have h15_rip' : s15.rip = e.base + 71#64 := by rw [h15_rip, h14_rip', rip_add, rip_add]
            have h15_load : bytesLoaded bytes1 e.base s15.mem := h15_mem ▸ h14_load
            have h15_mem' : s15.mem = e.cpu.mem := h15_mem.trans h14_mem'
            have h15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h15_regs, h14_rsp]
            have h15_df' : s15.flags.df = false := by rw [h15_df, h14_df']
            obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
                ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
              exec_fail_tail e s15 bytes1 instrAtGloas g71 g76 71 76 (by rw [bytes1_size]; omega) (by rw [bytes1_size]; omega) rfl
                rfl rfl rfl rfl hfetch h15_load h15_live h15_rip' (by rw [h15_mem', h15_rsp]; exact hcan_ret)
                h15_df' h15_rsp h15_mem' hbound8
            simp only [hc1, hc2, hc3, hc4, ↓reduceIte]; simp only [hc5, ↓reduceIte]
            let pfx15 := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
              (e.base + 19#64, g19), (e.base + 22#64, g22)] ++
              [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)] ++
              [(e.base + 32#64, g32), (e.base + 35#64, g35), (e.base + 38#64, g38)] ++
              [(e.base + 40#64, g40), (e.base + 43#64, g43)] ++
              [(e.base + 45#64, g45), (e.base + 48#64, g48)]
            have hrun : Run e.fetch e.cpu (pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f := by
              have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, g0), (s1.rip, g7), (s2.rip, g14),
                  (s3.rip, g19), (s4.rip, g22), (s5.rip, g24), (s6.rip, g27), (s7.rip, g30),
                  (s8.rip, g32), (s9.rip, g35), (s10.rip, g38), (s11.rip, g40), (s12.rip, g43),
                  (s13.rip, g45), (s14.rip, g48)] ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f :=
                .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
                  (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (hs5_eq ▸ .step h5_live hf24
                  (hs6_eq ▸ .step h6_live hf27 (hs7_eq ▸ .step h7_live hf30 (hs8_eq ▸ .step h8_live hf32
                  (hs9_eq ▸ .step h9_live hf35 (hs10_eq ▸ .step h10_live hf38 (hs11_eq ▸ .step h11_live hf40
                  (hs12_eq ▸ .step h12_live hf43 (hs13_eq ▸ .step h13_live hf45 (hs14_eq ▸ .step h14_live hf48
                  (by rw [← hs15_eq]; exact hrun_tail)))))))))))))))
              rw [hrip0', h1_rip', h2_rip', h3_rip', h4_rip', h5_rip', h6_rip', h7_rip',
                h8_rip', h9_rip', h10_rip', h11_rip', h12_rip', h13_rip', h14_rip'] at hrun0
              exact hrun0
            have hcl : closes 0 (pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) = true := by
              dsimp only [pfx15]; rfl
            have hmap : (pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd =
                [g0, g7, g14, g19, g22, g24, g27, g30, g32, g35, g38, g40, g43, g45, g48] ++ [g71, g76] := rfl
            have hobs : observe e.cpu ([g0, g7, g14, g19, g22, g24, g27, g30, g32, g35, g38, g40, g43, g45, g48] ++ [g71, g76]) =
                [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22), (s5, g24), (s6, g27), (s7, g30),
                  (s8, g32), (s9, g35), (s10, g38), (s11, g40), (s12, g43), (s13, g45), (s14, g48)] ++ observe s15 [g71, g76] := by
              simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq,
                hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq, hs14_eq, hs15_eq]; rfl
            have hreads_eq : dataBytes e false (observe e.cpu ((pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) =
                ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
                  DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩).filter
                  fun p => !(decide (stack e p)) && !(decide (code e p))) := by
              rw [hmap, hobs, dataBytes_append, ht_reads, List.append_nil]
              unfold dataBytes accessList
              simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
                hacc40, hacc43, hacc45, hacc48, List.filter_append]
            have hwrites_eq : dataBytes e true (observe e.cpu ((pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
              rw [hmap, hobs, dataBytes_append, ht_writes, List.append_nil]
              unfold dataBytes accessList
              simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
                hacc40, hacc43, hacc45, hacc48]
            have hcalls_eq : calls e (observe e.cpu ((pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
              rw [hmap, hobs, calls_append, ht_calls, List.append_nil]
              apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            have hstack_eq : stackUse e (observe e.cpu ((pfx15 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = 8 := by
              rw [hmap, hobs]
              apply stackUse_eq_of_const e _ 8
              · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
                · exact h8
                · dsimp only; rw [h1_rsp]; exact h8
                · dsimp only; rw [h2_rsp]; exact h8
                · dsimp only; rw [h3_rsp]; exact h8
                · dsimp only; rw [h4_rsp]; exact h8
                · dsimp only; rw [h5_rsp]; exact h8
                · dsimp only; rw [h6_rsp]; exact h8
                · dsimp only; rw [h7_rsp]; exact h8
                · dsimp only; rw [h8_rsp]; exact h8
                · dsimp only; rw [h9_rsp]; exact h8
                · dsimp only; rw [h10_rsp]; exact h8
                · dsimp only; rw [h11_rsp]; exact h8
                · dsimp only; rw [h12_rsp]; exact h8
                · dsimp only; rw [h13_rsp]; exact h8
                · dsimp only; rw [h14_rsp]; exact h8
                · have hobs_tail : observe s15 [g71, g76] = [(s15, g71), (X86.step g71 s15, g76)] := rfl
                  rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · dsimp only; rw [h15_rsp]; exact h8
                  · dsimp only
                    have hsp_m : (X86.step g71 s15).regs.get .rsp = s15.regs.get .rsp :=
                      (step_mov_eax4 s15 h15_live).2.2.2.2.2 .rsp (by decide)
                    rw [hsp_m, h15_rsp]; exact h8
              · simp
            have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc5]
            refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
              · intro p hp; dsimp only [project] at hp; rw [hwrites_eq] at hp; cases hp
              · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp; exact Or.inl (hin_EC p hp.1)
              · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
              · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
              · intro _; rfl
              · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
              · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
              · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
              · rfl
            · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
              intro g hg
              have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [hf_keep g hg1 hg2, h15_regs, h14_nv g hg]
            split
            · rename_i h_if; exfalso; omega
            · exact hreads_eq
            · rw [hspec_ov]; dsimp only [project]; exact hwrites_eq
          · -- hc5 : 2*C + 3*E ≠ 0
            have hzf14_f : s14.flags.zf = false := by rw [h14_zf']; exact decide_eq_false hc5
            obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Cpu, s15 = X86.step g48 s14 := ⟨_, rfl⟩
            have hst15 := step_jcc_fall .e 0x15#64 s14 h14_live (by simp [Cc.eval, hzf14_f]); have h_hs15_eq : _ := hs15_eq; dsimp only [g48] at h_hs15_eq; rw [← h_hs15_eq] at hst15
            obtain ⟨h15_live, h15_mem, h15_rip, h15_df, h15_regs⟩ := hst15
            have h15_rip' : s15.rip = e.base + 50#64 := by rw [h15_rip, h14_rip', rip_add]
            have h15_load : bytesLoaded bytes1 e.base s15.mem := h15_mem ▸ h14_load
            have hf50 : e.fetch s15 = some g50 := by
              rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s15 50 g50 h15_load h15_rip' rfl (by rw [bytes1_size]; decide)
            have hs15_rdx : s15.regs.get .rdx = 0#64 := by rw [h15_regs, h14_rdx]
            have hs15_rcx_ne : s15.regs.get .rcx ≠ 0#64 := by
              rw [h15_regs, hs14_rcx]
              intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc4] at this; exact hc5 this
            obtain ⟨s16, hs16_eq⟩ : ∃ s16 : Cpu, s16 = X86.step g50 s15 := ⟨_, rfl⟩
            have hst16 := step_div_rcx s15 h15_live hs15_rdx hs15_rcx_ne; rw [← hs16_eq] at hst16
            obtain ⟨h16_live, h16_mem, h16_rip, h16_df, h16_rax, h16_keep⟩ := hst16
            have h16_rip' : s16.rip = e.base + 53#64 := by rw [h16_rip, h15_rip', rip_add]
            have h16_load : bytesLoaded bytes1 e.base s16.mem := h16_mem ▸ h15_load
            have hf53 : e.fetch s16 = some g53 := by
              rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s16 53 g53 h16_load h16_rip' rfl (by rw [bytes1_size]; decide)
            obtain ⟨s17, hs17_eq⟩ : ∃ s17 : Cpu, s17 = X86.step g53 s16 := ⟨_, rfl⟩
            have hst17 := step_shr1 s16 h16_live; rw [show p7 = g53 from rfl] at hst17; rw [← hs17_eq] at hst17
            obtain ⟨h17_live, h17_mem, h17_rip, h17_df, h17_rax, h17_keep⟩ := hst17
            have h17_rip' : s17.rip = e.base + 56#64 := by rw [h17_rip, h16_rip', rip_add]
            have h17_load : bytesLoaded bytes1 e.base s17.mem := h17_mem ▸ h16_load
            have hf56 : e.fetch s17 = some g56 := by
              rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s17 56 g56 h17_load h17_rip' rfl (by rw [bytes1_size]; decide)
            obtain ⟨s18, hs18_eq⟩ : ∃ s18 : Cpu, s18 = X86.step g56 s17 := ⟨_, rfl⟩
            have hst18 := step_add_mem 0x80#64 s17 h17_live; have h_hs18_eq : _ := hs18_eq; dsimp only [g56] at h_hs18_eq; rw [← h_hs18_eq] at hst18
            obtain ⟨h18_live, h18_mem, h18_rip, h18_df, h18_cf, h18_rax, h18_keep⟩ := hst18
            have h18_rip' : s18.rip = e.base + 63#64 := by rw [h18_rip, h17_rip', rip_add]
            have h18_load : bytesLoaded bytes1 e.base s18.mem := h18_mem ▸ h17_load
            have h15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h15_regs, h14_rsp]
            have h16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h16_keep .rsp (by decide) (by decide), h15_rsp]
            have h17_rsp : s17.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h17_keep .rsp (by decide), h16_rsp]
            have h18_rsp : s18.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h18_keep .rsp (by decide), h17_rsp]
            have h17_mem' : s17.mem = e.cpu.mem := h17_mem.trans (h16_mem.trans (h15_mem.trans h14_mem'))
            have h18_mem' : s18.mem = e.cpu.mem := h18_mem.trans h17_mem'
            have h18_df' : s18.flags.df = false := by rw [h18_df, h17_df, h16_df, h15_df, h14_df']
            have h18_nv : ∀ g, g ∈ sysvCalleeSaved → s18.regs.get g = e.cpu.regs.get g := by
              intro g hg
              have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have hg2 : g ≠ .rdx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [h18_keep g hg1, h17_keep g hg1, h16_keep g hg1 hg2, h15_regs, h14_nv g hg]
            have h17_rdi : s17.regs.get .rdi = e.cpu.regs.get .rdi := by
              rw [h17_keep .rdi (by decide), h16_keep .rdi (by decide) (by decide), h15_regs, h14_rdi]
            have h18_rsi : s18.regs.get .rsi = e.cpu.regs.get .rsi := by
              rw [h18_keep .rsi (by decide), h17_keep .rsi (by decide), h16_keep .rsi (by decide) (by decide), h15_regs, h14_rsi]
            have hq_val : (s16.regs.get .rax).toNat =
                ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
              rw [h16_rax, h15_regs, h14_rax, hs14_rcx]
              have hnum : (BitVec.ofNat 64 ((3 * churnGloasAt m a) * consolidationChurnAt m a)).toNat =
                  (3 * churnGloasAt m a) * consolidationChurnAt m a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2]
              have hden : (BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)).toNat =
                  2 * consolidationChurnAt m a + 3 * churnGloasAt m a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc4]
              rw [hnum, hden, BitVec.toNat_ofNat]
              have hdiv_lt : ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) < 2 ^ 64 := by
                have := Nat.div_le_self ((3 * churnGloasAt m a) * consolidationChurnAt m a)
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)
                omega
              exact Nat.mod_eq_of_lt hdiv_lt
            have hs17_rax_nat : (s17.regs.get .rax).toNat =
                (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 := by
              rw [h17_rax, toNat_ushiftRight_one, hq_val]
            have h17_D : (s17.mem.readSize .q (s17.regs.get .rdi + 0x80#64)).toNat = delayAt m a := by
              rw [h17_mem', h17_rdi, hD_val, hD_nat]
            have h18_cf' : s18.flags.cf = decide (2 ^ 64 ≤
                delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2) := by
              rw [h18_cf, hs17_rax_nat, h17_D, Nat.add_comm]
            have hacc50 : accessOf g50 s15 = [] := by simp [accessOf, dataAccesses, operandAccess]
            have hacc53 : accessOf g53 s16 = [] := by simp [accessOf, dataAccesses, operandAccess]
            have hacc56 : accessOf g56 s17 = [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩] := by
              simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, h17_rdi, hadd_D]
            have hacc63 : accessOf g63 s18 = [] := by simp [accessOf, dataAccesses]
            have hf63 : e.fetch s18 = some g63 := by
              rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s18 63 g63 h18_load h18_rip' rfl (by rw [bytes1_size]; decide)
            by_cases hc6 : delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 < 2 ^ 64
            · have hcf18_f : s18.flags.cf = false := by
                rw [h18_cf']; simp [show ¬(2 ^ 64 ≤ delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2) by omega]
              obtain ⟨s19, hs19_eq⟩ : ∃ s19 : Cpu, s19 = X86.step g63 s18 := ⟨_, rfl⟩
              have hst19 := step_jcc_fall .b 6#64 s18 h18_live (by simp [Cc.eval, hcf18_f]); have h_hs19_eq : _ := hs19_eq; dsimp only [g63] at h_hs19_eq; rw [← h_hs19_eq] at hst19
              obtain ⟨h19_live, h19_mem, h19_rip, h19_df, h19_regs⟩ := hst19
              have h19_rip' : s19.rip = e.base + 65#64 := by rw [h19_rip, h18_rip', rip_add]
              have h19_load : bytesLoaded bytes1 e.base s19.mem := h19_mem ▸ h18_load
              have hf65 : e.fetch s19 = some g65 := by
                rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s19 65 g65 h19_load h19_rip' rfl (by rw [bytes1_size]; decide)
              obtain ⟨s20, hs20_eq⟩ : ∃ s20 : Cpu, s20 = X86.step g65 s19 := ⟨_, rfl⟩
              have hst20 := step_store_rsi s19 h19_live; have h_hs20_eq : _ := hs20_eq; dsimp only [g65] at h_hs20_eq; rw [← h_hs20_eq] at hst20
              obtain ⟨h20_live, h20_mem, h20_rip, h20_df, h20_keep⟩ := hst20
              have h20_rip' : s20.rip = e.base + 68#64 := by rw [h20_rip, h19_rip', rip_add]
              have hs19_rsi : s19.regs.get .rsi = addr a.out := by rw [h19_regs, h18_rsi, hrsi]
              have hs18_rax_eq : s18.regs.get .rax = BitVec.ofNat 64 (delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2) := by
                rw [h18_rax]; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, hs17_rax_nat, h17_D, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hc6, Nat.mod_eq_of_lt (by omega : (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 + delayAt m a < 2 ^ 64)]
                omega
              have hs19_rax : s19.regs.get .rax = BitVec.ofNat 64 (delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2) := by
                rw [h19_regs, hs18_rax_eq]
              have h20_mem' : s20.mem = e.cpu.mem.writeSize .q (addr a.out)
                  (BitVec.ofNat 64 (delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2)) := by
                rw [h20_mem, h19_mem, h18_mem', hs19_rsi, hs19_rax]
              have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes1.size) := by
                intro q hq hc; exact hdataApart q hq (by change (q - e.base).toNat < e.textSize; rw [htext]; exact hc)
              have h20_load : bytesLoaded bytes1 e.base s20.mem := by
                rw [h20_mem']; exact mem_writeSize_preserves_loaded bytes1 e.base e.cpu.mem a.out _ hfit_out hloaded hapart_code
              have hf68 : e.fetch s20 = some g68 := by
                rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s20 68 g68 h20_load h20_rip' rfl (by rw [bytes1_size]; decide)
              obtain ⟨s21, hs21_eq⟩ : ∃ s21 : Cpu, s21 = X86.step g68 s20 := ⟨_, rfl⟩
              have hst21 := step_xor_eax s20 h20_live; have h_hs21_eq : _ := hs21_eq; dsimp only [g68] at h_hs21_eq; rw [← h_hs21_eq] at hst21
              obtain ⟨h21_live, h21_mem, h21_rip, h21_df, h21_rax, h21_keep⟩ := hst21
              have h21_rip' : s21.rip = e.base + 70#64 := by rw [h21_rip, h20_rip', rip_add]
              have h21_load : bytesLoaded bytes1 e.base s21.mem := h21_mem ▸ h20_load
              have hf70 : e.fetch s21 = some g70 := by
                rw [hfetch]; exact fetchAt_of_loaded bytes1 instrAtGloas e.base s21 70 g70 h21_load h21_rip' rfl (by rw [bytes1_size]; decide)
              have h19_rsp : s19.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h19_regs, h18_rsp]
              have h20_rsp : s20.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h20_keep .rsp, h19_rsp]
              have h21_rsp : s21.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h21_keep .rsp (by decide), h20_rsp]
              have h21_mem' : s21.mem = e.cpu.mem.writeSize .q (addr a.out)
                  (BitVec.ofNat 64 (delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2)) := by
                rw [h21_mem, h20_mem']
              have hret_mem : s21.mem.readSize .q (s21.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
                rw [h21_rsp, h21_mem']
                exact readSize_q_writeSize_stack e.cpu.mem a.out _ (e.cpu.regs.get .rsp) hfit_out (stack_nw_out e m a hbound hstackApart)
              have h21_can : canonical (s21.mem.readSize .q (s21.regs.get .rsp)) = true := by rw [hret_mem]; exact hcan_ret
              obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step g70 s21 := ⟨_, rfl⟩
              have hst22 := step_ret s21 h21_live h21_can; have h_hf_eq : _ := hf_eq; dsimp only [g70] at h_hf_eq; rw [← h_hf_eq] at hst22
              obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp, hf_keep⟩ := hst22
              simp only [hc1, ↓reduceIte, hc2, hc3, hc4, hc5, hc6]
              let tr := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
                (e.base + 19#64, g19), (e.base + 22#64, g22)] ++
                [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)] ++
                [(e.base + 32#64, g32), (e.base + 35#64, g35), (e.base + 38#64, g38)] ++
                [(e.base + 40#64, g40), (e.base + 43#64, g43)] ++
                [(e.base + 45#64, g45), (e.base + 48#64, g48)] ++
                [(e.base + 50#64, g50), (e.base + 53#64, g53), (e.base + 56#64, g56), (e.base + 63#64, g63)] ++
                [(e.base + 65#64, g65), (e.base + 68#64, g68), (e.base + 70#64, g70)]
              have hrun : Run e.fetch e.cpu tr f := by
                change Run e.fetch e.cpu [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
                  (e.base + 19#64, g19), (e.base + 22#64, g22), (e.base + 24#64, g24),
                  (e.base + 27#64, g27), (e.base + 30#64, g30), (e.base + 32#64, g32),
                  (e.base + 35#64, g35), (e.base + 38#64, g38), (e.base + 40#64, g40),
                  (e.base + 43#64, g43), (e.base + 45#64, g45), (e.base + 48#64, g48),
                  (e.base + 50#64, g50), (e.base + 53#64, g53), (e.base + 56#64, g56),
                  (e.base + 63#64, g63), (e.base + 65#64, g65), (e.base + 68#64, g68),
                  (e.base + 70#64, g70)] f
                rw [← h21_rip', ← h20_rip', ← h19_rip', ← h18_rip', ← h17_rip', ← h16_rip', ← h15_rip',
                  ← h14_rip', ← h13_rip', ← h12_rip', ← h11_rip', ← h10_rip', ← h9_rip', ← h8_rip',
                  ← h7_rip', ← h6_rip', ← h5_rip', ← h4_rip', ← h3_rip', ← h2_rip', ← h1_rip', ← hrip0']
                exact .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
                  (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (hs5_eq ▸ .step h5_live hf24
                  (hs6_eq ▸ .step h6_live hf27 (hs7_eq ▸ .step h7_live hf30 (hs8_eq ▸ .step h8_live hf32
                  (hs9_eq ▸ .step h9_live hf35 (hs10_eq ▸ .step h10_live hf38 (hs11_eq ▸ .step h11_live hf40
                  (hs12_eq ▸ .step h12_live hf43 (hs13_eq ▸ .step h13_live hf45 (hs14_eq ▸ .step h14_live hf48
                  (hs15_eq ▸ .step h15_live hf50 (hs16_eq ▸ .step h16_live hf53 (hs17_eq ▸ .step h17_live hf56
                  (hs18_eq ▸ .step h18_live hf63 (hs19_eq ▸ .step h19_live hf65 (hs20_eq ▸ .step h20_live hf68
                  (hs21_eq ▸ .step h21_live hf70 (hf_eq ▸ .nil f))))))))))))))))))))))
              have hcl : closes 0 tr = true := by dsimp only [tr]; rfl
              have hmap : tr.map Prod.snd =
                  [g0, g7, g14, g19, g22, g24, g27, g30, g32, g35, g38, g40, g43, g45, g48,
                    g50, g53, g56, g63, g65, g68, g70] := rfl
              have hobs : observe e.cpu (tr.map Prod.snd) =
                  [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22), (s5, g24), (s6, g27), (s7, g30),
                    (s8, g32), (s9, g35), (s10, g38), (s11, g40), (s12, g43), (s13, g45), (s14, g48),
                    (s15, g50), (s16, g53), (s17, g56), (s18, g63), (s19, g65), (s20, g68), (s21, g70)] := by
                rw [hmap]
                simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq,
                  hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq, hs14_eq, hs15_eq,
                  hs16_eq, hs17_eq, hs18_eq, hs19_eq, hs20_eq, hs21_eq]
              have hacc65 : accessOf g65 s19 = [⟨true, addr a.out, 8⟩] := by
                simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs19_rsi]
              have hacc68 : accessOf g68 s20 = [] := by simp [accessOf, dataAccesses, operandAccess]
              have hacc70 : accessOf g70 s21 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
                simp [accessOf, dataAccesses, h21_rsp]
              have hret_filt := ret_accesses_filtered e s21 g70 rfl (by omega) (by omega) h21_rsp
              have hreads_eq : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
                  ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
                    DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩ ++
                    DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩).filter
                    fun p => !(decide (stack e p)) && !(decide (code e p))) := by
                rw [hobs]
                have hsp := hret_filt.1; rw [hacc70] at hsp
                simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
                unfold dataBytes accessList
                simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
                  hacc40, hacc43, hacc45, hacc48, hacc50, hacc53, hacc56, hacc63, hacc65, hacc68, hacc70, hsp,
                  List.filter_append, List.append_assoc]
              have hwrites_eq : dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
                  ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
                    fun p => !(decide (stack e p)) && !(decide (code e p))) := by
                rw [hobs]; unfold dataBytes accessList
                simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
                  hacc40, hacc43, hacc45, hacc48, hacc50, hacc53, hacc56, hacc63, hacc65, hacc68, hacc70]
              have hcalls_eq : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
                rw [hobs]; apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              have hstack_eq : stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
                rw [hobs]; apply stackUse_eq_of_const e _ 8
                · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact h8
                  · dsimp only; rw [h1_rsp]; exact h8
                  · dsimp only; rw [h2_rsp]; exact h8
                  · dsimp only; rw [h3_rsp]; exact h8
                  · dsimp only; rw [h4_rsp]; exact h8
                  · dsimp only; rw [h5_rsp]; exact h8
                  · dsimp only; rw [h6_rsp]; exact h8
                  · dsimp only; rw [h7_rsp]; exact h8
                  · dsimp only; rw [h8_rsp]; exact h8
                  · dsimp only; rw [h9_rsp]; exact h8
                  · dsimp only; rw [h10_rsp]; exact h8
                  · dsimp only; rw [h11_rsp]; exact h8
                  · dsimp only; rw [h12_rsp]; exact h8
                  · dsimp only; rw [h13_rsp]; exact h8
                  · dsimp only; rw [h14_rsp]; exact h8
                  · dsimp only; rw [h15_rsp]; exact h8
                  · dsimp only; rw [h16_rsp]; exact h8
                  · dsimp only; rw [h17_rsp]; exact h8
                  · dsimp only; rw [h18_rsp]; exact h8
                  · dsimp only; rw [h19_rsp]; exact h8
                  · dsimp only; rw [h20_rsp]; exact h8
                  · dsimp only; rw [h21_rsp]; exact h8
                · simp
              have hspec_ok : specVal m a = some (delayAt m a +
                  (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                    (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2) := by
                simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc4, hc6]; omega
              refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ok]
                  dsimp only [project]
                  refine ⟨by rw [hf_keep .rax (by decide), h21_rax]; rfl, ?_⟩
                  rw [hf_mem, h21_mem']
                  exact holdsU64_of_writeSize e.cpu.mem m a.out _ hmem_eq hfit_out hc6
                · intro p hp; dsimp only [project] at hp; rw [hwrites_eq, List.mem_filter] at hp; exact Or.inl (hin_o p hp.1)
                · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp
                  rcases List.mem_append.mp hp.1 with h12 | h3
                  · exact Or.inl (hin_EC p h12)
                  · exact Or.inl (hin_D p h3)
                · intro p hnw _ _; dsimp only [project]; rw [hf_mem, h21_mem']
                  exact unchanged_of_writeSize e.cpu.mem m a.out _ hmem_eq hfit_out p hnw
                · intro hne; exfalso; apply hne; dsimp only [project]; rw [hf_keep .rax (by decide), h21_rax]; rfl
                · intro _; rfl
                · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
                · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
                · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
                · rfl
              · refine ⟨by rw [hf_rip, hret_mem], by rw [hf_rsp, h21_rsp], ?_, by rw [hf_df, h21_df, h20_df, h19_df, h18_df']⟩
                intro g hg
                have hg1 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                have hg2 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                rw [hf_keep g hg1, h21_keep g hg2, h20_keep g, h19_regs, h18_nv g hg]
              split
              · exact hreads_eq
              · rename_i h_if; exfalso; exact h_if ⟨trivial, trivial, trivial, trivial, hc5⟩
              · rw [hspec_ok]; dsimp only [project]; exact hwrites_eq
            · -- hc6 false
              have hcf18_t : s18.flags.cf = true := by
                rw [h18_cf']; simp [show 2 ^ 64 ≤ delayAt m a + (((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)) / 2 by omega]
              have hcan_t : canonical (s18.rip + 2#64 + 6#64) = true := by rw [h18_rip', rip_add, rip_add]; exact hcan71
              obtain ⟨s19, hs19_eq⟩ : ∃ s19 : Cpu, s19 = X86.step g63 s18 := ⟨_, rfl⟩
              have hst19 := step_jcc_taken .b 6#64 s18 h18_live (by simp [Cc.eval, hcf18_t]) hcan_t; have h_hs19_eq : _ := hs19_eq; dsimp only [g63] at h_hs19_eq; rw [← h_hs19_eq] at hst19
              obtain ⟨h19_live, h19_mem, h19_rip, h19_df, h19_regs⟩ := hst19
              have h19_rip' : s19.rip = e.base + 71#64 := by rw [h19_rip, h18_rip', rip_add, rip_add]
              have h19_load : bytesLoaded bytes1 e.base s19.mem := h19_mem ▸ h18_load
              have h19_mem' : s19.mem = e.cpu.mem := h19_mem.trans h18_mem'
              have h19_rsp : s19.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h19_regs, h18_rsp]
              have h19_df' : s19.flags.df = false := by rw [h19_df, h18_df']
              obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
                  ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
                exec_fail_tail e s19 bytes1 instrAtGloas g71 g76 71 76 (by rw [bytes1_size]; omega) (by rw [bytes1_size]; omega) rfl
                  rfl rfl rfl rfl hfetch h19_load h19_live h19_rip' (by rw [h19_mem', h19_rsp]; exact hcan_ret)
                  h19_df' h19_rsp h19_mem' hbound8
              simp only [hc1, ↓reduceIte, hc2, hc3, hc4, hc5, hc6]
              let pfx19 := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
                (e.base + 19#64, g19), (e.base + 22#64, g22)] ++
                [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)] ++
                [(e.base + 32#64, g32), (e.base + 35#64, g35), (e.base + 38#64, g38)] ++
                [(e.base + 40#64, g40), (e.base + 43#64, g43)] ++
                [(e.base + 45#64, g45), (e.base + 48#64, g48)] ++
                [(e.base + 50#64, g50), (e.base + 53#64, g53), (e.base + 56#64, g56), (e.base + 63#64, g63)]
              have hrun : Run e.fetch e.cpu (pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f := by
                have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, g0), (s1.rip, g7), (s2.rip, g14),
                    (s3.rip, g19), (s4.rip, g22), (s5.rip, g24), (s6.rip, g27), (s7.rip, g30),
                    (s8.rip, g32), (s9.rip, g35), (s10.rip, g38), (s11.rip, g40), (s12.rip, g43),
                    (s13.rip, g45), (s14.rip, g48), (s15.rip, g50), (s16.rip, g53), (s17.rip, g56),
                    (s18.rip, g63)] ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f :=
                  .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
                    (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (hs5_eq ▸ .step h5_live hf24
                    (hs6_eq ▸ .step h6_live hf27 (hs7_eq ▸ .step h7_live hf30 (hs8_eq ▸ .step h8_live hf32
                    (hs9_eq ▸ .step h9_live hf35 (hs10_eq ▸ .step h10_live hf38 (hs11_eq ▸ .step h11_live hf40
                    (hs12_eq ▸ .step h12_live hf43 (hs13_eq ▸ .step h13_live hf45 (hs14_eq ▸ .step h14_live hf48
                    (hs15_eq ▸ .step h15_live hf50 (hs16_eq ▸ .step h16_live hf53 (hs17_eq ▸ .step h17_live hf56
                    (hs18_eq ▸ .step h18_live hf63 (by rw [← hs19_eq]; exact hrun_tail)))))))))))))))))))
                rw [hrip0', h1_rip', h2_rip', h3_rip', h4_rip', h5_rip', h6_rip', h7_rip',
                  h8_rip', h9_rip', h10_rip', h11_rip', h12_rip', h13_rip', h14_rip',
                  h15_rip', h16_rip', h17_rip', h18_rip'] at hrun0
                exact hrun0
              have hcl : closes 0 (pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) = true := by
                dsimp only [pfx19]; rfl
              have hmap : (pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd =
                  [g0, g7, g14, g19, g22, g24, g27, g30, g32, g35, g38, g40, g43, g45, g48,
                    g50, g53, g56, g63] ++ [g71, g76] := rfl
              have hobs : observe e.cpu ((pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd) =
                  [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22), (s5, g24), (s6, g27), (s7, g30),
                    (s8, g32), (s9, g35), (s10, g38), (s11, g40), (s12, g43), (s13, g45), (s14, g48),
                    (s15, g50), (s16, g53), (s17, g56), (s18, g63)] ++ observe s19 [g71, g76] := by
                rw [hmap]
                simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq,
                  hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq, hs14_eq, hs15_eq,
                  hs16_eq, hs17_eq, hs18_eq, hs19_eq]; rfl
              have hreads_eq : dataBytes e false (observe e.cpu ((pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) =
                  ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
                    DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩ ++
                    DataAccess.addresses ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩).filter
                    fun p => !(decide (stack e p)) && !(decide (code e p))) := by
                rw [hobs, dataBytes_append, ht_reads, List.append_nil]
                unfold dataBytes accessList
                simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
                  hacc40, hacc43, hacc45, hacc48, hacc50, hacc53, hacc56, hacc63, List.filter_append, List.append_assoc]
              have hwrites_eq : dataBytes e true (observe e.cpu ((pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
                rw [hobs, dataBytes_append, ht_writes, List.append_nil]
                unfold dataBytes accessList
                simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
                  hacc40, hacc43, hacc45, hacc48, hacc50, hacc53, hacc56, hacc63]
              have hcalls_eq : calls e (observe e.cpu ((pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
                rw [hobs, calls_append, ht_calls, List.append_nil]
                apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              have hstack_eq : stackUse e (observe e.cpu ((pfx19 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = 8 := by
                rw [hobs]; apply stackUse_eq_of_const e _ 8
                · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
                  · exact h8
                  · dsimp only; rw [h1_rsp]; exact h8
                  · dsimp only; rw [h2_rsp]; exact h8
                  · dsimp only; rw [h3_rsp]; exact h8
                  · dsimp only; rw [h4_rsp]; exact h8
                  · dsimp only; rw [h5_rsp]; exact h8
                  · dsimp only; rw [h6_rsp]; exact h8
                  · dsimp only; rw [h7_rsp]; exact h8
                  · dsimp only; rw [h8_rsp]; exact h8
                  · dsimp only; rw [h9_rsp]; exact h8
                  · dsimp only; rw [h10_rsp]; exact h8
                  · dsimp only; rw [h11_rsp]; exact h8
                  · dsimp only; rw [h12_rsp]; exact h8
                  · dsimp only; rw [h13_rsp]; exact h8
                  · dsimp only; rw [h14_rsp]; exact h8
                  · dsimp only; rw [h15_rsp]; exact h8
                  · dsimp only; rw [h16_rsp]; exact h8
                  · dsimp only; rw [h17_rsp]; exact h8
                  · dsimp only; rw [h18_rsp]; exact h8
                  · have hobs_tail : observe s19 [g71, g76] = [(s19, g71), (X86.step g71 s19, g76)] := rfl
                    rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · dsimp only; rw [h19_rsp]; exact h8
                    · dsimp only
                      have hsp_m : (X86.step g71 s19).regs.get .rsp = s19.regs.get .rsp :=
                        (step_mov_eax4 s19 h19_live).2.2.2.2.2 .rsp (by decide)
                      rw [hsp_m, h19_rsp]; exact h8
                · simp
              dsimp only [pfx19] at hreads_eq hwrites_eq hcalls_eq hstack_eq
              have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc4, hc6]
              refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
                · intro p hp; dsimp only [project] at hp; rw [hwrites_eq] at hp; cases hp
                · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp
                  rcases List.mem_append.mp hp.1 with h12 | h3
                  · exact Or.inl (hin_EC p h12)
                  · exact Or.inl (hin_D p h3)
                · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
                · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
                · intro _; rfl
                · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
                · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
                · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
                · rfl
              · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
                intro g hg
                have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                rw [hf_keep g hg1 hg2, h19_regs, h18_nv g hg]
              split
              · exact hreads_eq
              · rename_i h_if; exfalso; exact h_if ⟨trivial, trivial, trivial, trivial, hc5⟩
              · rw [hspec_ov]; dsimp only [project]; exact hwrites_eq
        · -- hc4 false
          have hcf12_t : s12.flags.cf = true := by
            rw [h12_cf']; simp [show 2 ^ 64 ≤ 2 * consolidationChurnAt m a + 3 * churnGloasAt m a by omega]
          have hcan_t : canonical (s12.rip + 2#64 + 0x1a#64) = true := by rw [h12_rip', rip_add, rip_add]; exact hcan71
          obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Cpu, s13 = X86.step g43 s12 := ⟨_, rfl⟩
          have hst13 := step_jcc_taken .b 0x1a#64 s12 h12_live (by simp [Cc.eval, hcf12_t]) hcan_t; have h_hs13_eq : _ := hs13_eq; dsimp only [g43] at h_hs13_eq; rw [← h_hs13_eq] at hst13
          obtain ⟨h13_live, h13_mem, h13_rip, h13_df, h13_regs⟩ := hst13
          have h13_rip' : s13.rip = e.base + 71#64 := by rw [h13_rip, h12_rip', rip_add, rip_add]
          have h13_load : bytesLoaded bytes1 e.base s13.mem := h13_mem ▸ h12_load
          have h13_mem' : s13.mem = e.cpu.mem := h13_mem.trans h12_mem'
          have h13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h13_regs, h12_rsp]
          have h13_df' : s13.flags.df = false := by rw [h13_df, h12_df']
          obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
              ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
            exec_fail_tail e s13 bytes1 instrAtGloas g71 g76 71 76 (by rw [bytes1_size]; omega) (by rw [bytes1_size]; omega) rfl
              rfl rfl rfl rfl hfetch h13_load h13_live h13_rip' (by rw [h13_mem', h13_rsp]; exact hcan_ret)
              h13_df' h13_rsp h13_mem' hbound8
          simp only [hc1, ↓reduceIte, hc2, hc3, hc4]
          let pfx13 := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
            (e.base + 19#64, g19), (e.base + 22#64, g22)] ++
            [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)] ++
            [(e.base + 32#64, g32), (e.base + 35#64, g35), (e.base + 38#64, g38)] ++
            [(e.base + 40#64, g40), (e.base + 43#64, g43)]
          have hrun : Run e.fetch e.cpu (pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f := by
            have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, g0), (s1.rip, g7), (s2.rip, g14),
                (s3.rip, g19), (s4.rip, g22), (s5.rip, g24), (s6.rip, g27), (s7.rip, g30),
                (s8.rip, g32), (s9.rip, g35), (s10.rip, g38), (s11.rip, g40),
                (s12.rip, g43)] ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f :=
              .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
                (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (hs5_eq ▸ .step h5_live hf24
                (hs6_eq ▸ .step h6_live hf27 (hs7_eq ▸ .step h7_live hf30 (hs8_eq ▸ .step h8_live hf32
                (hs9_eq ▸ .step h9_live hf35 (hs10_eq ▸ .step h10_live hf38 (hs11_eq ▸ .step h11_live hf40
                (hs12_eq ▸ .step h12_live hf43 (by rw [← hs13_eq]; exact hrun_tail)))))))))))))
            rw [hrip0', h1_rip', h2_rip', h3_rip', h4_rip', h5_rip', h6_rip', h7_rip',
              h8_rip', h9_rip', h10_rip', h11_rip', h12_rip'] at hrun0
            exact hrun0
          have hcl : closes 0 (pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) = true := by
            dsimp only [pfx13]; rfl
          have hmap : (pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd =
              [g0, g7, g14, g19, g22, g24, g27, g30, g32, g35, g38, g40, g43] ++ [g71, g76] := rfl
          have hobs : observe e.cpu ((pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd) =
              [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22), (s5, g24), (s6, g27), (s7, g30),
                (s8, g32), (s9, g35), (s10, g38), (s11, g40), (s12, g43)] ++ observe s13 [g71, g76] := by
            rw [hmap]
            simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq,
              hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq]; rfl
          have hreads_eq : dataBytes e false (observe e.cpu ((pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) =
              ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
                DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩).filter
                fun p => !(decide (stack e p)) && !(decide (code e p))) := by
            rw [hobs, dataBytes_append, ht_reads, List.append_nil]
            unfold dataBytes accessList
            simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
              hacc40, hacc43, List.filter_append]
          have hwrites_eq : dataBytes e true (observe e.cpu ((pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
            rw [hobs, dataBytes_append, ht_writes, List.append_nil]
            unfold dataBytes accessList
            simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38,
              hacc40, hacc43]
          have hcalls_eq : calls e (observe e.cpu ((pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
            rw [hobs, calls_append, ht_calls, List.append_nil]
            apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          have hstack_eq : stackUse e (observe e.cpu ((pfx13 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = 8 := by
            rw [hobs]; apply stackUse_eq_of_const e _ 8
            · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
              · exact h8
              · dsimp only; rw [h1_rsp]; exact h8
              · dsimp only; rw [h2_rsp]; exact h8
              · dsimp only; rw [h3_rsp]; exact h8
              · dsimp only; rw [h4_rsp]; exact h8
              · dsimp only; rw [h5_rsp]; exact h8
              · dsimp only; rw [h6_rsp]; exact h8
              · dsimp only; rw [h7_rsp]; exact h8
              · dsimp only; rw [h8_rsp]; exact h8
              · dsimp only; rw [h9_rsp]; exact h8
              · dsimp only; rw [h10_rsp]; exact h8
              · dsimp only; rw [h11_rsp]; exact h8
              · dsimp only; rw [h12_rsp]; exact h8
              · have hobs_tail : observe s13 [g71, g76] = [(s13, g71), (X86.step g71 s13, g76)] := rfl
                rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
                rcases hx with rfl | rfl
                · dsimp only; rw [h13_rsp]; exact h8
                · dsimp only
                  have hsp_m : (X86.step g71 s13).regs.get .rsp = s13.regs.get .rsp :=
                    (step_mov_eax4 s13 h13_live).2.2.2.2.2 .rsp (by decide)
                  rw [hsp_m, h13_rsp]; exact h8
            · simp
          dsimp only [pfx13] at hreads_eq hwrites_eq hcalls_eq hstack_eq
          have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc4]
          refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
            · intro p hp; dsimp only [project] at hp; rw [hwrites_eq] at hp; cases hp
            · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp; exact Or.inl (hin_EC p hp.1)
            · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
            · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
            · intro _; rfl
            · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
            · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
            · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
            · rfl
          · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
            intro g hg
            have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [hf_keep g hg1 hg2, h13_regs, h12_nv g hg]
          · simp only [false_and, and_false, ↓reduceIte]
            dsimp only [project]; exact hreads_eq
          · rw [hspec_ov]; dsimp only [project]; exact hwrites_eq
      · -- hc3 false
        have hcf10_t : s10.flags.cf = true := by
          rw [h10_cf']; simp [show 2 ^ 64 ≤ 2 * consolidationChurnAt m a by omega]
        have hcan_t : canonical (s10.rip + 2#64 + 0x1f#64) = true := by rw [h10_rip', rip_add, rip_add]; exact hcan71
        obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step g38 s10 := ⟨_, rfl⟩
        have hst11 := step_jcc_taken .b 0x1f#64 s10 h10_live (by simp [Cc.eval, hcf10_t]) hcan_t; have h_hs11_eq : _ := hs11_eq; dsimp only [g38] at h_hs11_eq; rw [← h_hs11_eq] at hst11
        obtain ⟨h11_live, h11_mem, h11_rip, h11_df, h11_regs⟩ := hst11
        have h11_rip' : s11.rip = e.base + 71#64 := by rw [h11_rip, h10_rip', rip_add, rip_add]
        have h11_load : bytesLoaded bytes1 e.base s11.mem := h11_mem ▸ h10_load
        have h11_mem' : s11.mem = e.cpu.mem := h11_mem.trans h10_mem'
        have h11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h11_regs, h10_rsp]
        have h11_df' : s11.flags.df = false := by rw [h11_df, h10_df']
        obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
            ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
          exec_fail_tail e s11 bytes1 instrAtGloas g71 g76 71 76 (by rw [bytes1_size]; omega) (by rw [bytes1_size]; omega) rfl
            rfl rfl rfl rfl hfetch h11_load h11_live h11_rip' (by rw [h11_mem', h11_rsp]; exact hcan_ret)
            h11_df' h11_rsp h11_mem' hbound8
        simp only [hc1, ↓reduceIte, hc2, hc3]
        let pfx11 := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
          (e.base + 19#64, g19), (e.base + 22#64, g22)] ++
          [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)] ++
          [(e.base + 32#64, g32), (e.base + 35#64, g35), (e.base + 38#64, g38)]
        have hrun : Run e.fetch e.cpu (pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f := by
          have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, g0), (s1.rip, g7), (s2.rip, g14),
              (s3.rip, g19), (s4.rip, g22), (s5.rip, g24), (s6.rip, g27), (s7.rip, g30),
              (s8.rip, g32), (s9.rip, g35), (s10.rip, g38)] ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f :=
            .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
              (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (hs5_eq ▸ .step h5_live hf24
              (hs6_eq ▸ .step h6_live hf27 (hs7_eq ▸ .step h7_live hf30 (hs8_eq ▸ .step h8_live hf32
              (hs9_eq ▸ .step h9_live hf35 (hs10_eq ▸ .step h10_live hf38 (by rw [← hs11_eq]; exact hrun_tail)))))))))))
          rw [hrip0', h1_rip', h2_rip', h3_rip', h4_rip', h5_rip', h6_rip', h7_rip',
            h8_rip', h9_rip', h10_rip'] at hrun0
          exact hrun0
        have hcl : closes 0 (pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) = true := by
          dsimp only [pfx11]; rfl
        have hmap : (pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd =
            [g0, g7, g14, g19, g22, g24, g27, g30, g32, g35, g38] ++ [g71, g76] := rfl
        have hobs : observe e.cpu ((pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd) =
            [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22), (s5, g24), (s6, g27), (s7, g30),
              (s8, g32), (s9, g35), (s10, g38)] ++ observe s11 [g71, g76] := by
          rw [hmap]
          simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq,
            hs8_eq, hs9_eq, hs10_eq, hs11_eq]; rfl
        have hreads_eq : dataBytes e false (observe e.cpu ((pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) =
            ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
              DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩).filter
              fun p => !(decide (stack e p)) && !(decide (code e p))) := by
          rw [hobs, dataBytes_append, ht_reads, List.append_nil]
          unfold dataBytes accessList
          simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38, List.filter_append]
        have hwrites_eq : dataBytes e true (observe e.cpu ((pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
          rw [hobs, dataBytes_append, ht_writes, List.append_nil]
          unfold dataBytes accessList
          simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, hacc32, hacc35, hacc38]
        have hcalls_eq : calls e (observe e.cpu ((pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
          rw [hobs, calls_append, ht_calls, List.append_nil]
          apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hstack_eq : stackUse e (observe e.cpu ((pfx11 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = 8 := by
          rw [hobs]; apply stackUse_eq_of_const e _ 8
          · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
            · exact h8
            · dsimp only; rw [h1_rsp]; exact h8
            · dsimp only; rw [h2_rsp]; exact h8
            · dsimp only; rw [h3_rsp]; exact h8
            · dsimp only; rw [h4_rsp]; exact h8
            · dsimp only; rw [h5_rsp]; exact h8
            · dsimp only; rw [h6_rsp]; exact h8
            · dsimp only; rw [h7_rsp]; exact h8
            · dsimp only; rw [h8_rsp]; exact h8
            · dsimp only; rw [h9_rsp]; exact h8
            · dsimp only; rw [h10_rsp]; exact h8
            · have hobs_tail : observe s11 [g71, g76] = [(s11, g71), (X86.step g71 s11, g76)] := rfl
              rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
              rcases hx with rfl | rfl
              · dsimp only; rw [h11_rsp]; exact h8
              · dsimp only
                have hsp_m : (X86.step g71 s11).regs.get .rsp = s11.regs.get .rsp :=
                  (step_mov_eax4 s11 h11_live).2.2.2.2.2 .rsp (by decide)
                rw [hsp_m, h11_rsp]; exact h8
          · simp
        dsimp only [pfx11] at hreads_eq hwrites_eq hcalls_eq hstack_eq
        have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3]
        refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
          · intro p hp; dsimp only [project] at hp; rw [hwrites_eq] at hp; cases hp
          · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp; exact Or.inl (hin_EC p hp.1)
          · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
          · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
          · intro _; rfl
          · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
          · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
          · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
          · rfl
        · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
          intro g hg
          have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hf_keep g hg1 hg2, h11_regs, h10_nv g hg]
        · simp only [false_and, and_false, ↓reduceIte]
          dsimp only [project]; exact hreads_eq
        · rw [hspec_ov]; dsimp only [project]; exact hwrites_eq
    · -- hc2 false
      have hcf7_t : s7.flags.cf = true := by
        rw [h7_cf']; simp [show 2 ^ 64 ≤ (3 * churnGloasAt m a) * consolidationChurnAt m a by omega]
      have hcan_t : canonical (s7.rip + 2#64 + 0x27#64) = true := by rw [h7_rip', rip_add, rip_add]; exact hcan71
      obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step g30 s7 := ⟨_, rfl⟩
      have hst8 := step_jcc_taken .b 0x27#64 s7 h7_live (by simp [Cc.eval, hcf7_t]) hcan_t; have h_hs8_eq : _ := hs8_eq; dsimp only [g30] at h_hs8_eq; rw [← h_hs8_eq] at hst8
      obtain ⟨h8_live, h8_mem, h8_rip, h8_df, h8_regs⟩ := hst8
      have h8_rip' : s8.rip = e.base + 71#64 := by rw [h8_rip, h7_rip', rip_add, rip_add]
      have h8_load : bytesLoaded bytes1 e.base s8.mem := h8_mem ▸ h7_load
      have h8_mem' : s8.mem = e.cpu.mem := h8_mem.trans h7_mem'
      have h8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h8_regs, h7_rsp]
      have h8_df' : s8.flags.df = false := by rw [h8_df, h7_df']
      obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
          ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
        exec_fail_tail e s8 bytes1 instrAtGloas g71 g76 71 76 (by rw [bytes1_size]; omega) (by rw [bytes1_size]; omega) rfl
          rfl rfl rfl rfl hfetch h8_load h8_live h8_rip' (by rw [h8_mem', h8_rsp]; exact hcan_ret)
          h8_df' h8_rsp h8_mem' hbound8
      simp only [hc1, ↓reduceIte, hc2]
      let pfx8 := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
        (e.base + 19#64, g19), (e.base + 22#64, g22)] ++
        [(e.base + 24#64, g24), (e.base + 27#64, g27), (e.base + 30#64, g30)]
      have hrun : Run e.fetch e.cpu (pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f := by
        have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, g0), (s1.rip, g7), (s2.rip, g14),
            (s3.rip, g19), (s4.rip, g22), (s5.rip, g24), (s6.rip, g27), (s7.rip, g30)] ++
            [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f :=
          .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
            (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (hs5_eq ▸ .step h5_live hf24
            (hs6_eq ▸ .step h6_live hf27 (hs7_eq ▸ .step h7_live hf30 (by rw [← hs8_eq]; exact hrun_tail))))))))
        rw [hrip0', h1_rip', h2_rip', h3_rip', h4_rip', h5_rip', h6_rip', h7_rip'] at hrun0
        exact hrun0
      have hcl : closes 0 (pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) = true := by
        dsimp only [pfx8]; rfl
      have hmap : (pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd =
          [g0, g7, g14, g19, g22, g24, g27, g30] ++ [g71, g76] := rfl
      have hobs : observe e.cpu ((pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd) =
          [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22), (s5, g24), (s6, g27), (s7, g30)] ++ observe s8 [g71, g76] := by
        rw [hmap]
        simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq, hs8_eq]; rfl
      have hreads_eq : dataBytes e false (observe e.cpu ((pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) =
          ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
            DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩).filter
            fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hobs, dataBytes_append, ht_reads, List.append_nil]
        unfold dataBytes accessList
        simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30, List.filter_append]
      have hwrites_eq : dataBytes e true (observe e.cpu ((pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
        rw [hobs, dataBytes_append, ht_writes, List.append_nil]
        unfold dataBytes accessList
        simp [hacc0, hacc7, hacc14, hacc19, hacc22, hacc24, hacc27, hacc30]
      have hcalls_eq : calls e (observe e.cpu ((pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
        rw [hobs, calls_append, ht_calls, List.append_nil]
        apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hstack_eq : stackUse e (observe e.cpu ((pfx8 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = 8 := by
        rw [hobs]; apply stackUse_eq_of_const e _ 8
        · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
          · exact h8
          · dsimp only; rw [h1_rsp]; exact h8
          · dsimp only; rw [h2_rsp]; exact h8
          · dsimp only; rw [h3_rsp]; exact h8
          · dsimp only; rw [h4_rsp]; exact h8
          · dsimp only; rw [h5_rsp]; exact h8
          · dsimp only; rw [h6_rsp]; exact h8
          · dsimp only; rw [h7_rsp]; exact h8
          · have hobs_tail : observe s8 [g71, g76] = [(s8, g71), (X86.step g71 s8, g76)] := rfl
            rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
            rcases hx with rfl | rfl
            · dsimp only; rw [h8_rsp]; exact h8
            · dsimp only
              have hsp_m : (X86.step g71 s8).regs.get .rsp = s8.regs.get .rsp :=
                (step_mov_eax4 s8 h8_live).2.2.2.2.2 .rsp (by decide)
              rw [hsp_m, h8_rsp]; exact h8
        · simp
      dsimp only [pfx8] at hreads_eq hwrites_eq hcalls_eq hstack_eq
      have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2]
      refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
        · intro p hp; dsimp only [project] at hp; rw [hwrites_eq] at hp; cases hp
        · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp; exact Or.inl (hin_EC p hp.1)
        · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
        · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
        · intro _; rfl
        · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
        · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
        · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
        · rfl
      · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
        intro g hg
        have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_keep g hg1 hg2, h8_regs, h7_nv g hg]
      · simp only [false_and, and_false, ↓reduceIte]
        dsimp only [project]; exact hreads_eq
      · rw [hspec_ov]; dsimp only [project]; exact hwrites_eq
  · -- hc1 false
    have hcf4_t : s4.flags.cf = true := by rw [h4_cf']; simp [show 2 ^ 64 ≤ 3 * churnGloasAt m a by omega]
    have hcan_t : canonical (s4.rip + 2#64 + 0x2f#64) = true := by rw [h4_rip', rip_add, rip_add]; exact hcan71
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step g22 s4 := ⟨_, rfl⟩
    have hst5 := step_jcc_taken .b 0x2f#64 s4 h4_live (by simp [Cc.eval, hcf4_t]) hcan_t; have h_hs5_eq : _ := hs5_eq; dsimp only [g22] at h_hs5_eq; rw [← h_hs5_eq] at hst5
    obtain ⟨h5_live, h5_mem, h5_rip, h5_df, h5_regs⟩ := hst5
    have h5_rip' : s5.rip = e.base + 71#64 := by rw [h5_rip, h4_rip', rip_add, rip_add]
    have h5_load : bytesLoaded bytes1 e.base s5.mem := h5_mem ▸ h4_load
    have h5_mem' : s5.mem = e.cpu.mem := h5_mem.trans h4_mem'
    have h5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [h5_regs, h4_rsp]
    have h5_df' : s5.flags.df = false := by rw [h5_df, h4_df']
    obtain ⟨f, hrun_tail, hcl_tail, hf_live, hf_mem, hf_df, hf_rip, hf_rax, hf_rsp, hf_keep,
        ht_reads, ht_writes, ht_calls, ht_stack⟩ :=
      exec_fail_tail e s5 bytes1 instrAtGloas g71 g76 71 76 (by rw [bytes1_size]; omega) (by rw [bytes1_size]; omega) rfl
        rfl rfl rfl rfl hfetch h5_load h5_live h5_rip' (by rw [h5_mem', h5_rsp]; exact hcan_ret)
        h5_df' h5_rsp h5_mem' hbound8
    simp only [hc1, ↓reduceIte]
    let pfx5 := [(e.base, g0), (e.base + 7#64, g7), (e.base + 14#64, g14),
      (e.base + 19#64, g19), (e.base + 22#64, g22)]
    have hrun : Run e.fetch e.cpu (pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f := by
      have hrun0 : Run e.fetch e.cpu ([(e.cpu.rip, g0), (s1.rip, g7), (s2.rip, g14),
          (s3.rip, g19), (s4.rip, g22)] ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) f :=
        .step hlive hf0 (hs1_eq ▸ .step h1_live hf7 (hs2_eq ▸ .step h2_live hf14
          (hs3_eq ▸ .step h3_live hf19 (hs4_eq ▸ .step h4_live hf22 (by rw [← hs5_eq]; exact hrun_tail)))))
      rw [hrip0', h1_rip', h2_rip', h3_rip', h4_rip'] at hrun0
      exact hrun0
    have hcl : closes 0 (pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]) = true := by
      dsimp only [pfx5]; rfl
    have hmap : (pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd =
        [g0, g7, g14, g19, g22] ++ [g71, g76] := rfl
    have hobs : observe e.cpu ((pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd) =
        [(e.cpu, g0), (s1, g7), (s2, g14), (s3, g19), (s4, g22)] ++ observe s5 [g71, g76] := by
      rw [hmap]
      simp only [observe, observe_append, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]; rfl
    have hreads_eq : dataBytes e false (observe e.cpu ((pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) =
        ((DataAccess.addresses ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩ ++
          DataAccess.addresses ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [hobs, dataBytes_append, ht_reads, List.append_nil]
      unfold dataBytes accessList
      simp [hacc0, hacc7, hacc14, hacc19, hacc22, List.filter_append]
    have hwrites_eq : dataBytes e true (observe e.cpu ((pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
      rw [hobs, dataBytes_append, ht_writes, List.append_nil]
      unfold dataBytes accessList
      simp [hacc0, hacc7, hacc14, hacc19, hacc22]
    have hcalls_eq : calls e (observe e.cpu ((pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = [] := by
      rw [hobs, calls_append, ht_calls, List.append_nil]
      apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstack_eq : stackUse e (observe e.cpu ((pfx5 ++ [(e.base + 71#64, g71), (e.base + 76#64, g76)]).map Prod.snd)) = 8 := by
      rw [hobs]; apply stackUse_eq_of_const e _ 8
      · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
        · exact h8
        · dsimp only; rw [h1_rsp]; exact h8
        · dsimp only; rw [h2_rsp]; exact h8
        · dsimp only; rw [h3_rsp]; exact h8
        · dsimp only; rw [h4_rsp]; exact h8
        · have hobs_tail : observe s5 [g71, g76] = [(s5, g71), (X86.step g71 s5, g76)] := rfl
          rw [hobs_tail, List.mem_cons, List.mem_singleton] at hx
          rcases hx with rfl | rfl
          · dsimp only; rw [h5_rsp]; exact h8
          · dsimp only
            have hsp_m : (X86.step g71 s5).regs.get .rsp = s5.regs.get .rsp :=
              (step_mov_eax4 s5 h5_live).2.2.2.2.2 .rsp (by decide)
            rw [hsp_m, h5_rsp]; exact h8
      · simp
    dsimp only [pfx5] at hreads_eq hwrites_eq hcalls_eq hstack_eq
    have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1]
    refine ⟨f, hrun, hcl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]; rw [result_iff_specVal, hspec_ov]; dsimp only [project]; rw [hf_rax]; rfl
      · intro p hp; dsimp only [project] at hp; rw [hwrites_eq] at hp; cases hp
      · intro p hp; dsimp only [project] at hp; rw [hreads_eq, List.mem_filter] at hp; exact Or.inl (hin_EC p hp.1)
      · intro p _ _ _; dsimp only [project]; rw [hf_mem, hmem_eq]
      · intro _ p _; dsimp only [project]; rw [hf_mem, hmem_eq]
      · intro _; rfl
      · intro c hc; dsimp only [project] at hc; rw [hcalls_eq] at hc; cases hc
      · dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl _
      · dsimp only [project]; first | (simp [stepBound, hfk]) | (simp [stepBound]; split <;> omega)
      · rfl
    · refine ⟨hf_rip, hf_rsp, ?_, hf_df⟩
      intro g hg
      have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hf_keep g hg1 hg2, h5_regs, h4_nv g hg]
    split
    · rename_i h_if; exfalso; omega
    · exact hreads_eq
    · rw [hspec_ov]; dsimp only [project]; exact hwrites_eq

/-! ## Top-Level Required Theorems -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent hadm
  rcases hadm with ⟨⟨_, hadm_core, hbound⟩, hfmatch⟩
  by_cases hfk : a.fork = .gloas
  · obtain ⟨f, hrun, hcl, hguar, hret, _, _⟩ :=
      exec_gloas e m a hent hfk hadm_core hfmatch hbound
    refine ⟨⟨f, project e f (runTrace e m a), ⟨runTrace e m a, hrun, hcl, rfl⟩⟩, fun f' run' hexec => ?_⟩
    obtain ⟨tr', hrun', hcl', rfl⟩ := hexec
    obtain ⟨htr_eq, hf_eq⟩ := closes_unique hrun hcl hrun' hcl'
    subst htr_eq; subst hf_eq
    exact ⟨hguar, hret⟩
  · obtain ⟨f, hrun, hcl, hguar, hret, _, _⟩ :=
      exec_preGloas e m a hent hfk hadm_core hfmatch hbound
    refine ⟨⟨f, project e f (runTrace e m a), ⟨runTrace e m a, hrun, hcl, rfl⟩⟩, fun f' run' hexec => ?_⟩
    obtain ⟨tr', hrun', hcl', rfl⟩ := hexec
    obtain ⟨htr_eq, hf_eq⟩ := closes_unique hrun hcl hrun' hcl'
    subst htr_eq; subst hf_eq
    exact ⟨hguar, hret⟩

private theorem readLE_congr {m1 m2 : Memory} {p w : Nat}
    (h : ∀ j, j < w → m1 (addr (p + j)) = m2 (addr (p + j))) :
    readLE m1 p w = readLE m2 p w := by
  induction w generalizing p with
  | zero => rfl
  | succ w ih =>
    unfold readLE byteAt
    have h0 : m1 (addr p) = m2 (addr p) := by simpa using h 0 (by omega)
    have hrest : readLE m1 (p + 1) w = readLE m2 (p + 1) w := by
      apply ih; intro j hj
      have hj1 := h (j + 1) (by omega)
      rwa [show p + (j + 1) = (p + 1) + j by omega] at hj1
    rw [h0, hrest]

private theorem u64At_config_congr {m1 m2 : Memory} {a : Args} {disp : Nat}
    (hfit : Fits a.config CONFIG_SIZE) (hdisp : disp + 8 ≤ CONFIG_SIZE)
    (hmem : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p) :
    u64At m1 (a.config + disp) = u64At m2 (a.config + disp) := by
  unfold u64At
  apply readLE_congr
  intro j hj
  apply hmem
  · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec, readable, Within, Lantern.Reference.addr]
    unfold Fits CONFIG_SIZE at hfit
    dsimp only [CONFIG_SIZE] at hdisp ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + disp + j < 2 ^ 64)]
    omega
  · intro h; cases h

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ hadm₁ hadm₂ hpub hmem hex₁ hex₂
  rcases hadm₁ with ⟨⟨_, hadm1_core, hbound1⟩, hfmatch1⟩
  rcases hadm₂ with ⟨⟨_, hadm2_core, hbound2⟩, hfmatch2⟩
  rcases hex₁ with ⟨tr₁, hrun₁, hcl₁, rfl⟩
  rcases hex₂ with ⟨tr₂, hrun₂, hcl₂, rfl⟩
  have hfit : Fits a.config CONFIG_SIZE := hent₁.2.1
  have hD : delayAt m₁ a = delayAt m₂ a :=
    u64At_config_congr hfit (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega) hmem
  have hQ : churnAt m₁ a = churnAt m₂ a :=
    u64At_config_congr hfit (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega) hmem
  have hE : churnGloasAt m₁ a = churnGloasAt m₂ a :=
    u64At_config_congr hfit (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega) hmem
  have hC : consolidationChurnAt m₁ a = consolidationChurnAt m₂ a :=
    u64At_config_congr hfit (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega) hmem
  have hspec_eq : specVal m₁ a = specVal m₂ a := by
    unfold specVal
    rw [hD, hQ, hE, hC]
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    rcases hpub with ⟨hbase, htext, _, hbound, _, hrsp, _, _⟩
    funext p
    have hdec : ∀ {P Q : Prop} [d1 : Decidable P] [d2 : Decidable Q], (P ↔ Q) →
        @decide P d1 = @decide Q d2 := by
      intro P Q d1 d2 h
      cases d1 with
      | isTrue hp => exact (decide_eq_true (h.mp hp)).symm
      | isFalse hnp => exact (decide_eq_false (mt h.mpr hnp)).symm
    have hst : stack e₁ p ↔ stack e₂ p := by unfold stack stackLow; rw [hbound, hrsp]
    have hcd : code e₁ p ↔ code e₂ p := by unfold code; rw [hbase, htext]
    rw [hdec hst, hdec hcd]
  by_cases hfk : a.fork = .gloas
  · obtain ⟨f₁', hrun₁', hcl₁', hguar₁, _, hreads₁, hwrites₁⟩ :=
      exec_gloas e₁ m₁ a hent₁ hfk hadm1_core hfmatch1 hbound1
    obtain ⟨f₂', hrun₂', hcl₂', hguar₂, _, hreads₂, hwrites₂⟩ :=
      exec_gloas e₂ m₂ a hent₂ hfk hadm2_core hfmatch2 hbound2
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    have htr_eq : runTrace e₁ m₁ a = runTrace e₂ m₂ a := by
      have hbase := hpub.1
      unfold runTrace; simp only [hbase, hE, hC, hD, hQ]
    have hlen : (runTrace e₁ m₁ a).length = (runTrace e₂ m₂ a).length := by rw [htr_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [project] at hreads₁ hreads₂ ⊢
      rw [hreads₁, hreads₂, hE, hC, hfilt]
    · dsimp only [project] at hwrites₁ hwrites₂ ⊢
      rw [hwrites₁, hwrites₂, hspec_eq, hfilt]
    · have hc1 : (project e₁ f₁ (runTrace e₁ m₁ a)).calls = [] := by
        have h := hguar₁.calls
        cases hcc : (project e₁ f₁ (runTrace e₁ m₁ a)).calls with
        | nil => rfl
        | cons x xs => exfalso; exact List.not_mem_nil (h x (by rw [hcc]; simp))
      have hc2 : (project e₂ f₂ (runTrace e₂ m₂ a)).calls = [] := by
        have h := hguar₂.calls
        cases hcc : (project e₂ f₂ (runTrace e₂ m₂ a)).calls with
        | nil => rfl
        | cons x xs => exfalso; exact List.not_mem_nil (h x (by rw [hcc]; simp))
      rw [hc1, hc2]
    · dsimp only [project]
    · dsimp only [project]; exact hlen
  · obtain ⟨f₁', hrun₁', hcl₁', hguar₁, _, hreads₁, hwrites₁⟩ :=
      exec_preGloas e₁ m₁ a hent₁ hfk hadm1_core hfmatch1 hbound1
    obtain ⟨f₂', hrun₂', hcl₂', hguar₂, _, hreads₂, hwrites₂⟩ :=
      exec_preGloas e₂ m₂ a hent₂ hfk hadm2_core hfmatch2 hbound2
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    have htr_eq : runTrace e₁ m₁ a = runTrace e₂ m₂ a := by
      have hbase := hpub.1
      unfold runTrace; simp only [hbase, hE, hC, hD, hQ]
    have hlen : (runTrace e₁ m₁ a).length = (runTrace e₂ m₂ a).length := by rw [htr_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [project] at hreads₁ hreads₂ ⊢
      rw [hreads₁, hreads₂, hfilt]
    · dsimp only [project] at hwrites₁ hwrites₂ ⊢
      rw [hwrites₁, hwrites₂, hD, hQ, hfilt]
    · have hc1 : (project e₁ f₁ (runTrace e₁ m₁ a)).calls = [] := by
        have h := hguar₁.calls
        cases hcc : (project e₁ f₁ (runTrace e₁ m₁ a)).calls with
        | nil => rfl
        | cons x xs => exfalso; exact List.not_mem_nil (h x (by rw [hcc]; simp))
      have hc2 : (project e₂ f₂ (runTrace e₂ m₂ a)).calls = [] := by
        have h := hguar₂.calls
        cases hcc : (project e₂ f₂ (runTrace e₂ m₂ a)).calls with
        | nil => rfl
        | cons x xs => exfalso; exact List.not_mem_nil (h x (by rw [hcc]; simp))
      rw [hc1, hc2]
    · dsimp only [project]
    · dsimp only [project]; exact hlen

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.phase0, 0x20000, 0x30000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.config)).set .rsi (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAtPre base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ⟨by decide, by unfold Fits CONFIG_SIZE; decide,
    by decide, by unfold Fits; decide, by unfold Apart CONFIG_SIZE; simp only [a]; omega⟩,
    ⟨⟨⟨_, hv, him⟩, ?_, rfl⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 31; bv_omega
        · rintro ⟨h1, h2⟩; dsimp only [a, CONFIG_SIZE] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 31
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.X86_64.lantern_compute_min_epochs_for_block_requests