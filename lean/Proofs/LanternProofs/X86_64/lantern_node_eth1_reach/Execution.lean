import LanternProofs.NodeEth1Reach.Arithmetic
import LanternModels.X86_64.lantern_node_eth1_reachImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_eth1_reach

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_eth1_reach
open Lantern.Reference Lantern.Reference.NodeEth1Reach
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeEth1Reach
abbrev loadSeconds : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev loadDistance : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 8 }), 4⟩
abbrev mulNodes : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev joMul : Instr := ⟨.jcc .o 11, 2⟩
abbrev doubleLow : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩
abbrev jcDouble : Instr := ⟨.jcc .b 6, 2⟩
abbrev storeSize : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev failure : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

abbrev rawImage := bytes0

def program : List (Nat × Instr × List UInt8) :=
  [(0, loadSeconds, [0x48, 0x8b, 0x07]), (3, loadDistance, [0x48, 0x8b, 0x4f, 8]),
   (7, mulNodes, [0x48, 0xf7, 0xe1]), (10, joMul, [0x70, 11]),
   (12, doubleLow, [0x48, 0x01, 0xc0]), (15, jcDouble, [0x72, 6]),
   (17, storeSize, [0x48, 0x89, 6]), (20, success, [0x31, 0xc0]),
   (22, returnInst, [0xc3]), (23, failure, [0xb8, 4, 0, 0, 0]), (28, returnInst, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = rawImage.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : rawImage.size = 29 := by decide

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = rawImage.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded rawImage e.base
  fetch : e.fetch = fetchAt rawImage instrAt e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 9

theorem fetch {e : Env} (hm : Match e) {s : Cpu}
    (hload : bytesLoaded rawImage e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 29) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }

theorem movMemStep (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem movImmStep (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step ⟨.mov .d (.reg r) (.imm v), 5⟩ s = next (put s r (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem mulNodesStep (s : Cpu) (h : Live s) :
    step mulNodes s =
      next { put (put s .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).1)
                 .rdx (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).2 with
        flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get .rcx))
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3 := by
  simp [step, Cpu.stopped, h, Cpu.readOperand, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, getReg_q, Value.writeView]

theorem doubleLowStep (s : Cpu) (h : Live s) :
    step doubleLow s =
      next { put s .rax (s.regs.get .rax + s.regs.get .rax) with
        flags := Flags.add .q (s.regs.get .rax) (s.regs.get .rax) s.flags } 3 := by
  rw [step_add_reg_reg .q .rax .rax h]
  simp [getReg_q, Value.writeView, Flags.addResult]

theorem storeStep (s : Cpu) (h : Live s) :
    step storeSize s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) } 3 := by
  rw [step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem successStep (s : Cpu) (h : Live s) :
    step success s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem returnStep (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInst s = { put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

end Lantern.Proofs.X86_64.lantern_node_eth1_reach
