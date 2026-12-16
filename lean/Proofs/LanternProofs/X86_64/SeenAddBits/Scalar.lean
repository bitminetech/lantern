import LanternProofs.X86_64.SeenAddBits.Steps

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (32) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 4 mem ∧ b.regs.get .r10 = addr v ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .r10 (s.mem.readSize .q
      (s.regs.get .rdi + addr (32)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read4 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 4 mem) (hb : b = step (op4) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 8 mem ∧ b.regs.get .r9 = addr v ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have hh : step (op4) s = (s.setReg .q .r9 (s.mem.readSize .q
      (s.regs.get .rdi + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op4,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read28 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 28 mem) (hb : b = step (op28) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 31 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op28) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op28,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read34 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 34 mem) (hb : b = step (op34) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 37 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op34) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rdx + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op34,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read41 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 41 mem) (hb : b = step (op41) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 45 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op41) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rdx + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op41,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read49 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 49 mem) (hb : b = step (op49) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 53 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op49) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rdx + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op49,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read57 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 57 mem) (hb : b = step (op57) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 61 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op57) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rdx + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op57,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read65 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 65 mem) (hb : b = step (op65) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 69 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op65) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rsi + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op65,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read73 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 73 mem) (hb : b = step (op73) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 77 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op73) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rsi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op73,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read81 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 81 mem) (hb : b = step (op81) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 85 mem ∧ b.regs.get .r11 = addr v ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  have hh : step (op81) s = (s.setReg .q .r11 (s.mem.readSize .q
      (s.regs.get .rsi + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op81,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]

end Lantern.X86_64.SeenAddBits
