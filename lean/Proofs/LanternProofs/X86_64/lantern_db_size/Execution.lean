import LanternProofs.DbSize.Arithmetic
import LanternModels.X86_64.lantern_db_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_db_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_db_size
open Lantern.Reference Lantern.Reference.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev loadRoots : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }), 4⟩
abbrev testRoots : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev jzRoots : Instr := ⟨.jcc .e 56, 2⟩
abbrev priorRoot : Instr := ⟨.lea .q .rcx { base := some .rax, disp := -1 }, 4⟩
abbrev testAnd : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rcx), 3⟩
abbrev jnzAnd : Instr := ⟨.jcc .ne 47, 2⟩
abbrev copyRoots : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
abbrev shiftRoots : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 61), 4⟩
abbrev jnzShift : Instr := ⟨.jcc .ne 38, 2⟩
abbrev rootBytes : Instr := ⟨.lea .q .r8 { index := some .rax, scale := .s8 }, 8⟩
abbrev loadSlots : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev loadStride : Instr := ⟨.mov .d (.reg .rcx) (.imm 104), 5⟩
abbrev mulSlots : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev jcMul : Instr := ⟨.jcc .b 17, 2⟩
abbrev addParts : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
abbrev jcParts : Instr := ⟨.jcc .b 12, 2⟩
abbrev addFixed : Instr := ⟨.bin .add .q (.reg .r8) (.imm 64), 4⟩
abbrev jcFixed : Instr := ⟨.jcc .b 6, 2⟩
abbrev storeSize : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .r8), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev failure : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

/-- Complete encoding map, including the sign-extended LEA displacement and all Jcc displacements. -/
def program : List (Nat × Instr × List UInt8) :=
  [(0, loadRoots, [0x48, 0x8b, 0x47, 8]),
   (4, testRoots, [0x48, 0x85, 0xc0]),
   (7, jzRoots, [0x74, 56]),
   (9, priorRoot, [0x48, 0x8d, 0x48, 0xff]),
   (13, testAnd, [0x48, 0x85, 0xc8]),
   (16, jnzAnd, [0x75, 47]),
   (18, copyRoots, [0x48, 0x89, 0xc1]),
   (21, shiftRoots, [0x48, 0xc1, 0xe9, 61]),
   (25, jnzShift, [0x75, 38]),
   (27, rootBytes, [0x4c, 0x8d, 0x04, 0xc5, 0, 0, 0, 0]),
   (35, loadSlots, [0x48, 0x8b, 0x07]),
   (38, loadStride, [0xb9, 104, 0, 0, 0]),
   (43, mulSlots, [0x48, 0xf7, 0xe1]),
   (46, jcMul, [0x72, 17]),
   (48, addParts, [0x49, 0x01, 0xc0]),
   (51, jcParts, [0x72, 12]),
   (53, addFixed, [0x49, 0x83, 0xc0, 64]),
   (57, jcFixed, [0x72, 6]),
   (59, storeSize, [0x4c, 0x89, 6]),
   (62, success, [0x31, 0xc0]),
   (64, returnInst, [0xc3]),
   (65, failure, [0xb8, 4, 0, 0, 0]),
   (70, returnInst, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = bytes0.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : bytes0.size = 71 := by decide

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded bytes0 e.base
  fetch : e.fetch = fetchAt bytes0 instrAt e.base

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

def stepBound (_ : Memory) (_ : Args) : Nat := 21

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 71) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }

theorem movMemStep (s : Cpu) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := off }), len⟩ s =
      next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) := by
  rw [step_mov_reg_mem .q .rax _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem movRegStep (s : Cpu) (h : Live s) :
    step copyRoots s = next (put s .rcx (s.regs.get .rax)) 3 := by
  rw [step_mov_reg_reg .q .rcx .rax h]
  simp [Value.writeView, getReg_q]

theorem testRegStep (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.bin .test .q (.reg .rax) (.reg r), 3⟩ s =
      next { s with
        flags := Flags.logic .q (s.regs.get .rax &&& s.regs.get r)
          (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 3 := by
  rw [step_test_reg_reg .q .rax r h]
  simp [getReg_q, trunc_q]

private theorem leaBaseStep (s : Cpu) (d : Val) (h : Live s) :
    step ⟨.lea .q .rcx { base := some .rax, disp := d }, 4⟩ s =
      next (put s .rcx (s.regs.get .rax + d)) 4 := by
  rw [step_lea .q .rcx _ h rfl]
  simp [Ea.offset, Value.writeView]

theorem priorRootStep (s : Cpu) (h : Live s) :
    step priorRoot s = next (put s .rcx (s.regs.get .rax + -(1#64))) 4 :=
  leaBaseStep s (-1) h

theorem rootBytesStep (s : Cpu) (h : Live s) :
    step rootBytes s = next (put s .r8 (s.regs.get .rax * 8)) 8 := by
  rw [step_lea .q .r8 _ h rfl]
  simp [Ea.offset, Value.writeView, Scale.toVal]

theorem shiftRootsStep (s : Cpu) (h : Live s) :
    step shiftRoots s =
      next { put s .rcx (s.regs.get .rcx >>> 61) with
        flags := Flags.shiftFlags .shr .q (s.regs.get .rcx) (s.regs.get .rcx >>> 61) 61
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4 := by
  rw [step_shift_reg_nonzero .shr .q .rcx 61 h (by decide)]
  simp only [show Flags.shiftCount .q 61 = 61 from rfl, getReg_q, trunc_q]
  rfl

theorem movImmStep (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step ⟨.mov .d (.reg r) (.imm v), 5⟩ s = next (put s r (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem mulSlotsStep (s : Cpu) (h : Live s) :
    step mulSlots s =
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
      next { put s .r8 (s.regs.get .r8 + 64) with
        flags := Flags.add .q (s.regs.get .r8) 64 s.flags } 4 := by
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

end Lantern.Proofs.X86_64.lantern_db_size
