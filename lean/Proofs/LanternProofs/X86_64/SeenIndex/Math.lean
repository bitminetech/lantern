import LanternProofs.X86_64.SeenIndex.Scalar

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem step11 {mem : Mem} (h : At e s i mem) (ht : t = step op11 s) :
    At e t (i+3) mem ∧ t.regs.get .rcx = s.regs.get .r10 ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op11,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step19 {mem : Mem} (h : At e s i mem) (ht : t = step op19 s) :
    At e t (i+3) mem ∧ t.regs.get .rcx = s.regs.get .rcx - 1 ∧
      ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op19,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step93 {mem : Mem} (h : At e s i mem) (ht : t = step op93 s) :
    At e t (i+3) mem ∧ t.regs.get .rax = s.regs.get .r9 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op93,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step96 {mem : Mem} (h : At e s i mem) (ht : t = step op96 s) :
    At e t (i+4) mem ∧ t.regs.get .rax = s.regs.get .rax >>> 29 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op96,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step100 {mem : Mem} (h : At e s i mem) (ht : t = step op100 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 ^^^ s.regs.get .rax ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op100,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step32 {mem : Mem} (h : At e s i mem) (ht : t = step op32 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .r10 - 1 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op32,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step8 {mem : Mem} (h : At e s i mem) (ht : t = step op8 s) :
    At e t (i+3) mem ∧ t.regs.get .r11 = s.regs.get .r11 + s.regs.get .rdi ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op8,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step103 {mem : Mem} (h : At e s i mem) (ht : t = step op103 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 &&& s.regs.get .r10 ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op103,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step113 {mem : Mem} (h : At e s i mem) (ht : t = step op113 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 + 1 ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op113,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step43 {mem : Mem} (h : At e s i mem) (ht : t = step op43 s) :
    At e t (i+3) mem ∧ t.regs.get .rsi = s.regs.get .rsi + s.regs.get .rdi ∧
      ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op43,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step54 {mem : Mem} (h : At e s i mem) (ht : t = step op54 s) :
    At e t (i+3) mem ∧ t.regs.get .r8 = s.regs.get .r8 + 1 ∧
      ∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op54,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step126 {mem : Mem} (h : At e s i mem) (ht : t = step op126 s) :
    At e t (i+3) mem ∧ t.regs.get .rdx = s.regs.get .rdx - 1 ∧
      ∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op126,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step122 {mem : Mem} (h : At e s i mem) (ht : t = step op122 s) :
    At e t (i+4) mem ∧ t.regs.get .rsi = s.regs.get .rsi + 32 ∧
      ∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op122,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step67 {mem : Mem} (h : At e s i mem) (ht : t = step op67 s)
    (p v : Nat) (loc : s.regs.get .rsi + addr 24 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r9 = s.regs.get .r9 + addr v ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have eq : step op67 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rsi + addr 24)) s.flags)).setReg .q .r9
      ((s.regs.get .r9) + (s.mem.readSize .q (s.regs.get .rsi + addr 24)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step78 {mem : Mem} (h : At e s i mem) (ht : t = step op78 s)
    (p v : Nat) (loc : s.regs.get .rsi + addr 16 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r9 = s.regs.get .r9 + addr v ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have eq : step op78 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rsi + addr 16)) s.flags)).setReg .q .r9
      ((s.regs.get .r9) + (s.mem.readSize .q (s.regs.get .rsi + addr 16)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step89 {mem : Mem} (h : At e s i mem) (ht : t = step op89 s)
    (p v : Nat) (loc : s.regs.get .rsi + addr 8 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r9 = s.regs.get .r9 + addr v ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have eq : step op89 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rsi + addr 8)) s.flags)).setReg .q .r9
      ((s.regs.get .r9) + (s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.SeenIndex
