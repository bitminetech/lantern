import LanternProofs.X86_64.BuilderPaymentQuorum.Branch

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem step_mov_d_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped,hlive]
  have heq : X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s =
      (s.setReg .d dst (Value.trunc .d v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, Size.mask, regs_set_same,
      Bool.false_eq_true, ↓reduceIte, BitVec.and_assoc, BitVec.and_self]
  · intro g hg
    simp [Cpu.setRip, Cpu.setReg]
    exact regs_set_ne s.regs dst g hg.symm _

theorem step_shift_shr (dst : GPR) (amt : BitVec 8)
    (hamt : 0 < Flags.shiftCount .q amt ∧ Flags.shiftCount .q amt < 64)
    (s : Cpu) (hlive : s.ms = none) :
    let n := Flags.shiftCount .q amt
    let res := s.regs.get dst >>> n
    let s' := X86.step ⟨.shift .shr .q (.reg dst) (.imm8 amt), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (res = 0#64) ∧
    s'.regs.get dst = res ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped,hlive]
  have hnz : Flags.shiftCount .q amt ≠ 0 := by omega
  dsimp only
  have heq : X86.step ⟨.shift .shr .q (.reg dst) (.imm8 amt), 4⟩ s =
      let n := Flags.shiftCount .q amt
      let a := s.regs.get dst
      let res := a >>> n
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shr .q a res n
          s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setReg
        .q dst res).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      getReg_q, hnz, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Cpu.undefBit]
  rw [heq]; dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change Value.isZero .q (s.regs.get dst >>> Flags.shiftCount .q amt) = _
    simp only [Value.isZero, trunc_q]
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact beq_iff_eq
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_mul_reg (src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get src
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    s'.regs.get .rdx = (Value.mulPair .q lo a).2 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.reg src), len⟩ s =
      let a := s.regs.get src
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

theorem mulPair_hi_zero_iff (x y : BitVec 64) :
    ((Value.mulPair .q x y).2 == 0#64) = decide (x.toNat * y.toNat < 2 ^ 64) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  have hx := x.isLt; have hy := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hbv : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) = 0#64 ↔
      (x.toNat * y.toNat) / 2 ^ 64 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using this
    · intro h; simp [h]
  by_cases hlt : x.toNat * y.toNat < 2 ^ 64
  · have hz : (x.toNat * y.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    simp [hlt, hbv.mpr hz]
  · have hpos : 0 < (x.toNat * y.toNat) / 2 ^ 64 := Nat.div_pos (by omega) (by decide)
    have hne : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) ≠ 0#64 := fun h => by
      have := hbv.mp h; omega
    simp [hlt, hne]

theorem mulPair_fst_toNat (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  change BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hlt]

/-! ## Execution & Observation Proofs -/

theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step i59 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0; apply hrcx; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i59 s =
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

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
