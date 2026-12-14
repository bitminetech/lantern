import LanternReference.ApiPendingKind
import LanternModels.X86_64.lantern_api_pending_kindImage
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_node_pending.Points
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_api_pending_kind

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev loadOp : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
abbrev imm (v : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm v), 5⟩
abbrev cmp (v : Val) : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm v), 4⟩
abbrev adjust (v : Val) : Instr := ⟨.lea .q .rax {base := some .rdx, disp := v}, 4⟩
abbrev je : Instr := ⟨.jcc .e 14, 2⟩
abbrev jae : Instr := ⟨.jcc .ae 4, 2⟩
abbrev store : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
abbrev zero : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev ret : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, loadOp, [0x48, 0x8b, 0x17]),
   (3, imm 2, [0xb8, 2, 0, 0, 0]),
   (8, cmp 14, [0x48, 0x83, 0xfa, 14]),
   (12, je, [0x74, 14]),
   (14, adjust (-75), [0x48, 0x8d, 0x42, 0xb5]),
   (18, cmp 78, [0x48, 0x83, 0xfa, 78]),
   (22, jae, [0x73, 4]),
   (24, adjust (-15), [0x48, 0x8d, 0x42, 0xf1]),
   (28, store, [0x48, 0x89, 6]),
   (31, zero, [0x31, 0xc0]),
   (33, ret, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem encoding : (program.flatMap fun row => row.2.2) = bytes0.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : bytes0.size = 34 := by decide

structure Match (e : Env) (preset : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = preset ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded bytes0 e.base
  fetch : e.fetch = fetchAt bytes0 instrAt e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floating (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floating f = floating e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 11

def pathOffsets (k : Kind) : List Nat :=
  match k with
  | .consolidations => [0, 3, 8, 12, 28, 31, 33]
  | .builderPayments | .builderWithdrawals => [0, 3, 8, 12, 14, 18, 22, 28, 31, 33]
  | .deposits | .partialWithdrawals => [0, 3, 8, 12, 14, 18, 22, 24, 28, 31, 33]

def path (e : Env) (k : Kind) : List (Val × Instr) :=
  (pathOffsets k).map (fun i => (e.base + addr i, (instrAt i).getD ret))

theorem pathCloses (e : Env) (k : Kind) : closes 0 (path e k) = true := by cases k <;> rfl

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
abbrev next (s : Cpu) (n : Nat) : Cpu := {s with rip := s.rip + addr n}

theorem loadStep (s : Cpu) (live : Live s) :
    step loadOp s = next (put s .rdx (s.mem.readSize .q (s.regs.get .rdi))) 3 := by
  rw [step_mov_reg_mem .q .rdx _ live rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem immStep (s : Cpu) (v : Val) (live : Live s) :
    step (imm v) s = next (put s .rax (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d .rax v live]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem cmpStep (s : Cpu) (v : Val) (live : Live s) :
    step (cmp v) s = next {s with flags := Flags.sub .q (s.regs.get .rdx) v s.flags} 4 := by
  rw [step_cmp_reg_imm .q .rdx v live]
  simp [getReg_q, trunc_q]

theorem adjustStep (s : Cpu) (v : Val) (live : Live s) :
    step (adjust v) s = next (put s .rax (s.regs.get .rdx + v)) 4 := by
  rw [step_lea .q .rax _ live rfl]
  simp [Ea.offset, Value.writeView]

theorem storeStep (s : Cpu) (live : Live s) :
    step store s =
      next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax)} 3 := by
  rw [step_mov_mem_reg .q _ .rax live rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

def clear (s : Cpu) : Cpu := next
  {put s .rax 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2

theorem zeroStep (s : Cpu) (live : Live s) : step zero s = clear s := by
  simp [clear, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem retStep (s : Cpu) (live : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step ret s = {put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp)} := by
  rw [step_ret_taken live (by simpa [Cpu.readMem] using hc)]
  rfl

end Lantern.Proofs.X86_64.lantern_api_pending_kind
