import LanternProofs.X86_64.SeenAddKey.Scalar

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem step36 {mem : Mem} (h : At e s i mem) (ht : t = step op36 s) :
    At e t (i+3) mem ∧ t.regs.get .rax = s.regs.get .r9 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op36,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step39 {mem : Mem} (h : At e s i mem) (ht : t = step op39 s) :
    At e t (i+4) mem ∧ t.regs.get .rax = s.regs.get .rax >>> 29 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op39,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step43 {mem : Mem} (h : At e s i mem) (ht : t = step op43 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 ^^^ s.regs.get .rax ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op43,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step50 {mem : Mem} (h : At e s i mem) (ht : t = step op50 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .r10 - 1 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op50,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step57 {mem : Mem} (h : At e s i mem) (ht : t = step op57 s) :
    At e t (i+3) mem ∧ t.regs.get .r11 = s.regs.get .r11 + s.regs.get .rdi ∧
      ∀ g, g ≠ .r11 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op57,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step60 {mem : Mem} (h : At e s i mem) (ht : t = step op60 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 &&& s.regs.get .r10 ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op60,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step71 {mem : Mem} (h : At e s i mem) (ht : t = step op71 s) :
    At e t (i+3) mem ∧ t.regs.get .r9 = s.regs.get .r9 + 1 ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op71,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step80 {mem : Mem} (h : At e s i mem) (ht : t = step op80 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .rax ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op80,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step83 {mem : Mem} (h : At e s i mem) (ht : t = step op83 s) :
    At e t (i+4) mem ∧ t.regs.get .r10 = s.regs.get .r10 <<< 5 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op83,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step91 {mem : Mem} (h : At e s i mem) (ht : t = step op91 s) :
    At e t (i+3) mem ∧ t.regs.get .r10 = s.regs.get .r10 + s.regs.get .rdi ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op91,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step124 {mem : Mem} (h : At e s i mem) (ht : t = step op124 s) :
    At e t (i+3) mem ∧ t.regs.get .rax = s.regs.get .rax + 1 ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [ht]
  simp only [op124,X86.step,live,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult,Flags.subResult,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step10 {mem : Mem} (h : At e s i mem) (ht : t = step op10 s)
    (p v : Nat) (loc : s.regs.get .rsi + addr 24 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r9 = s.regs.get .r9 + addr v ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have eq : step op10 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rsi + addr 24)) s.flags)).setReg .q .r9
      ((s.regs.get .r9) + (s.mem.readSize .q (s.regs.get .rsi + addr 24)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step21 {mem : Mem} (h : At e s i mem) (ht : t = step op21 s)
    (p v : Nat) (loc : s.regs.get .rsi + addr 16 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r9 = s.regs.get .r9 + addr v ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have eq : step op21 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rsi + addr 16)) s.flags)).setReg .q .r9
      ((s.regs.get .r9) + (s.mem.readSize .q (s.regs.get .rsi + addr 16)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step32 {mem : Mem} (h : At e s i mem) (ht : t = step op32 s)
    (p v : Nat) (loc : s.regs.get .rsi + addr 8 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r9 = s.regs.get .r9 + addr v ∧
      ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  have eq : step op32 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .rsi + addr 8)) s.flags)).setReg .q .r9
      ((s.regs.get .r9) + (s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem step87 {mem : Mem} (h : At e s i mem) (ht : t = step op87 s)
    (p v : Nat) (loc : s.regs.get .rdi + addr 8 = addr p) (fit : Fits p 8)
    (val : u64At mem.read p = v) :
    At e t (i+4) mem ∧ t.regs.get .r10 = s.regs.get .r10 + addr v ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have eq : step op87 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rdi + addr 8)) s.flags)).setReg .q .r10
      ((s.regs.get .r10) + (s.mem.readSize .q (s.regs.get .rdi + addr 8)))).setRip (s.rip + 4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op87,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,Flags.addResult] <;> rfl
  rw [ht,eq,loc,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) fit,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.X86_64.SeenAddKey
