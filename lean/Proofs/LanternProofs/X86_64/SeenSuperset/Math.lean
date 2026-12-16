import LanternProofs.X86_64.SeenSuperset.Scalar

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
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

theorem step101 {mem : Mem} (h : At e s i mem) (ht : t = step op101 s) :
    At e t (i+4) mem ∧ t.regs.get .rdi = s.regs.get .rdi + 7 ∧
      ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op101,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step105 {mem : Mem} (h : At e s i mem) (ht : t = step op105 s) :
    At e t (i+4) mem ∧ t.regs.get .rdi = s.regs.get .rdi >>> 3 ∧
      ∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op105,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step109 {mem : Mem} (h : At e s i mem) (ht : t = step op109 s) :
    At e t (i+3) mem ∧ t.regs.get .r11 = 0 ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op109,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.setReg,Regs.get_set_same,Value.writeView,Cpu.getReg] <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step131 {mem : Mem} (h : At e s i mem) (ht : t = step op131 s) :
    At e t (i+3) mem ∧ t.regs.get .r11 = s.regs.get .r11 + 1 ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op131,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step136 {mem : Mem} (h : At e s i mem) (ht : t = step op136 s) :
    At e t (i+7) mem ∧ t.regs.get .r9 = s.regs.get .r9 + 320 ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op136,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step143 {mem : Mem} (h : At e s i mem) (ht : t = step op143 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .r10 - 1 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op143,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.SeenSuperset
