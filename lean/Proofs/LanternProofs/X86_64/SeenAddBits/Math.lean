import LanternProofs.X86_64.SeenAddBits.Scalar

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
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
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits,
    Bool.false_eq_true, ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem step8 {mem : Mem} (h : At e s i mem) (ht : t = step op8 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 + s.regs.get .rdi ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op8,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step11 {mem : Mem} (h : At e s i mem) (ht : t = step op11 s) :
    At e t (i+7) mem ∧ t.regs.get .r11 = (Value.imulPair .q (s.regs.get .r10) 320).1 ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op11,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step18 {mem : Mem} (h : At e s i mem) (ht : t = step op18 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 + s.regs.get .r11 ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op18,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step21 {mem : Mem} (h : At e s i mem) (ht : t = step op21 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .r10 + 1 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op21,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step89 {mem : Mem} (h : At e s i mem) (ht : t = step op89 s) :
    At e t (i+4) mem ∧ t.regs.get .r11 = s.regs.get .r11 + 7 ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op89,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step93 {mem : Mem} (h : At e s i mem) (ht : t = step op93 s) :
    At e t (i+4) mem ∧ t.regs.get .r11 = s.regs.get .r11 >>> 3 ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op93,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step97 {mem : Mem} (h : At e s i mem) (ht : t = step op97 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = 0 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op97,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.setReg,Regs.get_set_same,Value.writeView,Cpu.getReg] <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step100 {mem : Mem} (h : At e s i mem) (ht : t = step op100 s) :
    At e t (i+2) mem ∧ t.regs.get .rax = 0 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op100,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.setReg,Regs.get_set_same,Value.writeView,Cpu.getReg] <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step117 {mem : Mem} (h : At e s i mem) (ht : t = step op117 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .r10 + 1 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op117,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.SeenAddBits
