import LanternProofs.X86_64.SeenSuperset.Steps

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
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


theorem read97 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 97 mem) (hb : b = step (op97) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 101 mem ∧ b.regs.get .rdi = addr v ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step (op97) s = (s.setReg .q .rdi (s.mem.readSize .q
      (s.regs.get .rsi + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op97,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read20 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 20 mem) (hb : b = step (op20) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 23 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op20) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op20,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read28 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 28 mem) (hb : b = step (op28) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 32 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op28) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op28,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read38 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 38 mem) (hb : b = step (op38) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 42 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op38) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op38,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read48 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 48 mem) (hb : b = step (op48) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 52 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op48) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op48,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read58 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 58 mem) (hb : b = step (op58) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 61 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op58) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdx + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op58,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read67 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 67 mem) (hb : b = step (op67) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 71 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op67) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdx + addr (8)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op67,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read77 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 77 mem) (hb : b = step (op77) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 81 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op77) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdx + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op77,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem read87 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 87 mem) (hb : b = step (op87) s)
    (loc v : Nat) (ptr : s.regs.get .rdx + addr (24) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 91 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op87) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdx + addr (24)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op87,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]

end Lantern.X86_64.SeenSuperset
