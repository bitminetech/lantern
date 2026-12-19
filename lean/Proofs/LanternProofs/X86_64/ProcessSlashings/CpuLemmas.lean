import LanternProofs.SlashingPenaltySpan
import LanternProofs.X86_64.ProcessSlashings.Branches

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

theorem sameAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,addrVal hx,addrVal hy]
theorem wordEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x - addr y == 0) = true ↔ x = y := by
  rw [beq_iff_eq,← sameAddr hx hy]
  constructor
  · intro h
    have ha := congrArg (· + addr y) h
    simpa [BitVec.sub_add_cancel] using ha
  · intro h;rw [h,BitVec.sub_self];rfl
theorem notEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (!(addr x - addr y == 0)) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,wordEq hx hy]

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

theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hp : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  constructor
  · intro h
    have h0 : (x * y) / 2 ^ 64 = 0 := by
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,BitVec.toNat_zero] using congrArg BitVec.toNat h
    exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 64)).mp h0
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

theorem mulPair_hi_zero_iff (x y : BitVec 64) :
    ((Value.mulPair .q x y).2 == 0#64) = decide (x.toNat * y.toNat < 2 ^ 64) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact high_zero_iff _ _ x.isLt y.isLt

theorem mulPair_fst_toNat (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  change BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hlt]


end Lantern.Proofs.X86_64.ProcessSlashings
