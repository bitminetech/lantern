import LanternProofs.StoreSize.Arithmetic
import LanternModels.X86_64.lantern_store_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_store_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_store_size
open Lantern.Reference Lantern.Reference.StoreSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev loadValidators : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 8 }), 4⟩
abbrev copyValidators : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
abbrev shiftValidators : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 59), 4⟩
abbrev jnzShift : Instr := ⟨.jcc .ne 37, 2⟩
abbrev validatorBytes : Instr := ⟨.shift .shl .q (.reg .r8) (.imm8 5), 4⟩
abbrev loadNodes : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev loadStride (p : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (addr (nodeStride p))), 5⟩
abbrev mulNodes : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev jcMul : Instr := ⟨.jcc .b 20, 2⟩
abbrev addParts : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
abbrev jcParts : Instr := ⟨.jcc .b 15, 2⟩
abbrev addFixed : Instr := ⟨.bin .add .q (.reg .r8) (.imm 2224), 7⟩
abbrev jcFixed : Instr := ⟨.jcc .b 6, 2⟩
abbrev storeSize : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .r8), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev failure : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

def rawImage : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, loadValidators, [0x4c, 0x8b, 0x47, 8]),
   (4, copyValidators, [0x4c, 0x89, 0xc1]),
   (7, shiftValidators, [0x48, 0xc1, 0xe9, 59]),
   (11, jnzShift, [0x75, 37]),
   (13, validatorBytes, [0x49, 0xc1, 0xe0, 5]),
   (17, loadNodes, [0x48, 0x8b, 0x07]),
   (20, loadStride p, [0xb9, UInt8.ofNat (nodeStride p), UInt8.ofNat (nodeStride p / 256), 0, 0]),
   (25, mulNodes, [0x48, 0xf7, 0xe1]),
   (28, jcMul, [0x72, 20]),
   (30, addParts, [0x49, 0x01, 0xc0]),
   (33, jcParts, [0x72, 15]),
   (35, addFixed, [0x49, 0x81, 0xc0, 0xb0, 8, 0, 0]),
   (42, jcFixed, [0x72, 6]),
   (44, storeSize, [0x4c, 0x89, 6]),
   (47, success, [0x31, 0xc0]),
   (49, returnInst, [0xc3]),
   (50, failure, [0xb8, 4, 0, 0, 0]),
   (55, returnInst, [0xc3])]

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  ((program p).find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding (p : Preset) :
    ((program p).flatMap fun row => row.2.2) = (rawImage p).data.toList ∧
    ((program p).map fun row => (row.1, row.2.1.len)) =
      ((program p).map fun row => (row.1, row.2.2.length)) := by cases p <;> decide

theorem imageSize (p : Preset) : (rawImage p).size = 56 := by cases p <;> decide

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = (if p = .mainnet then 0 else 1)
  offset : e.entryOffset = 0
  size : e.textSize = (rawImage p).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (rawImage p) e.base
  fetch : e.fetch = fetchAt (rawImage p) (instrAt p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 16

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded (rawImage p) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 56) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }

theorem movMemStep (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem movRegStep (s : Cpu) (h : Live s) :
    step copyValidators s = next (put s .rcx (s.regs.get .r8)) 3 := by
  rw [step_mov_reg_reg .q .rcx .r8 h]
  simp [Value.writeView, getReg_q]

theorem shiftValidatorsStep (s : Cpu) (h : Live s) :
    step shiftValidators s =
      next { put s .rcx (s.regs.get .rcx >>> 59) with
        flags := Flags.shiftFlags .shr .q (s.regs.get .rcx) (s.regs.get .rcx >>> 59) 59
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4 := by
  rw [step_shift_reg_nonzero .shr .q .rcx 59 h (by decide)]
  simp only [show Flags.shiftCount .q 59 = 59 from rfl, getReg_q, trunc_q]
  rfl

theorem validatorBytesStep (s : Cpu) (h : Live s) :
    step validatorBytes s =
      next { put s .r8 (s.regs.get .r8 <<< 5) with
        flags := Flags.shiftFlags .shl .q (s.regs.get .r8) (s.regs.get .r8 <<< 5) 5
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4 := by
  rw [step_shift_reg_nonzero .shl .q .r8 5 h (by decide)]
  simp only [show Flags.shiftCount .q 5 = 5 from rfl, getReg_q, trunc_q]
  rfl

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

theorem addPartsStep (s : Cpu) (h : Live s) :
    step addParts s =
      next { put s .r8 (s.regs.get .r8 + s.regs.get .rax) with
        flags := Flags.add .q (s.regs.get .r8) (s.regs.get .rax) s.flags } 3 := by
  rw [step_add_reg_reg .q .r8 .rax h]
  simp [getReg_q, Value.writeView, Flags.addResult]

theorem addFixedStep (s : Cpu) (h : Live s) :
    step addFixed s =
      next { put s .r8 (s.regs.get .r8 + 2224) with
        flags := Flags.add .q (s.regs.get .r8) 2224 s.flags } 7 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, Value.writeView, Flags.addResult]

theorem storeStep (s : Cpu) (h : Live s) :
    step storeSize s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .r8) } 3 := by
  rw [step_mov_mem_reg .q _ .r8 h rfl]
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

end Lantern.Proofs.X86_64.lantern_store_size
