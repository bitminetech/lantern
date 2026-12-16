import LanternProofs.X86_64.GloasConsolidation.Chunk

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem cc_b_sub_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult, uval_q]

theorem selectMax (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem quotient (s : Cpu) (ea : Ea) (hlive : s.ms = none)
    (hlock : ea.lock = false) (hrdx : s.regs.get .rdx = 0#64)
    (hdiv_nz : s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) ≠ 0#64) :
    let s' := X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat /
      (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem ea) =
      s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) := by
    simp [Cpu.readOperand, Cpu.readMem]
  have hcnz : (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat ≠ 0 := by
    intro h0; apply hdiv_nz; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem ea)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat /
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat %
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat)) := by
    rw [hhi, ha]; unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat /
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 7#64) (.mem ea)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 7#64)) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step i58 s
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
  have heq : X86.step i58 s =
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

theorem step_product (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i61 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.imulPair .q (s.regs.get .rax) (s.regs.get .rcx)).1 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .rax (.reg .rcx) none (len := 4) hlive rfl rfl
  dsimp only [i61]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.mulFlags], ?_, ?_⟩
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

theorem imulPair_q_of_small (k c : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63) :
    (Value.imulPair .q (BitVec.ofNat 64 k) (BitVec.ofNat 64 c)).1 = BitVec.ofNat 64 (k * c) := by
  have hklt : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hclt : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmk : Value.msb .q (BitVec.ofNat 64 k) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hklt]
    exact Nat.testBit_lt_two_pow hk
  have hmc : Value.msb .q (BitVec.ofNat 64 c) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hclt]
    exact Nat.testBit_lt_two_pow hc
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits, Bool.false_eq_true,
    ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]


theorem step_billion (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i49 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 1000000000#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i49 s = (s.setReg .q .rcx 1000000000#64).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, wellFormed2,
      Operand.isMem]
  rw [heq]
  refine ⟨hlive,rfl,rfl,rfl,?_,?_⟩
  · rw [Cpu.setRip_regs,setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs,setReg_q_ne _ _ _ _ hg]

theorem chosen (x y : Val) (f : Flags) :
    (if Cc.eval .b (Flags.sub .q x y f) then y else x).toNat = max y.toNat x.toNat := by
  rw [cc_b_sub_q]
  split
  next le => exact (Nat.max_eq_left (Nat.le_of_lt (of_decide_eq_true le))).symm
  next ge => exact (Nat.max_eq_right (Nat.le_of_not_gt (fun h => ge (decide_eq_true h)))).symm

theorem keepPair (save : Saved e s)
    (same : ∀ g, g ≠ .rax → g ≠ .rdx → t.regs.get g = s.regs.get g) : Saved e t := by
  intro g hg
  have no : g ≠ .rax ∧ g ≠ .rdx := by
    constructor <;> rintro rfl <;> simp [sysvCalleeSaved] at hg
  exact (same g no.1 no.2).trans (save g hg)

end Lantern.Proofs.X86_64.GloasConsolidation
