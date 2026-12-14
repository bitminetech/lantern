import LanternReference.FinalizedSlot
import LanternModels.X86_64.lantern_finalized_slotImage
import LanternProofs.X86_64.lantern_db_size.Execution

namespace Lantern.Proofs.X86_64.lantern_finalized_slot

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open lantern_db_size (put next)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def imageBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem imageSize (p : Preset) : (imageBytes p).size = 29 := by cases p <;> decide

abbrev load : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev copy : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
abbrev scale (p : Preset) : Instr :=
  ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (shift p))), 4⟩
abbrev limit (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (64 - shift p))), 4⟩
abbrev fits : Instr := ⟨.jcc .e 7, 2⟩
abbrev setMax : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
abbrev store : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
abbrev setOK := lantern_db_size.success
abbrev ret := lantern_db_size.returnInst

def encoded (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, load, [0x48, 0x8b, 0x07]), (3, copy, [0x48, 0x89, 0xc1]),
   (6, scale p, [0x48, 0xc1, 0xe0, (shift p).toUInt8]),
   (10, limit p, [0x48, 0xc1, 0xe9, (64 - shift p).toUInt8]),
   (14, fits, [0x74, 7]), (16, setMax, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (23, store, [0x48, 0x89, 0x06]), (26, setOK, [0x31, 0xc0]), (28, ret, [0xc3])]

theorem programEncoding (p : Preset) :
    ((encoded p).flatMap fun row => row.2.2) = (imageBytes p).data.toList ∧
    ((encoded p).map fun row => (row.1, row.2.1.len)) =
      ((encoded p).map fun row => (row.1, row.2.2.length)) := by cases p <;> decide

theorem noRelocations : relocations0 = [] ∧ relocations1 = [] := by decide

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  ((encoded p).find? fun row => row.1 == off).map fun row => row.2.1

def variantIndex : Preset → Nat
  | .mainnet => 0
  | .minimal => 1

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork.isSome ∧ v.imageIdx = variantIndex p
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base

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

def stepBound (_ : Memory) (_ : Args) : Nat := 9

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded (imageBytes p) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 29) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

theorem loadStep (s : Cpu) (h : Live s) :
    step load s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi))) 3 := by
  have hs := lantern_db_size.movMemStep s (0#64) 3 h
  change step load s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + 0#64))) 3 at hs
  rwa [BitVec.add_zero] at hs

theorem copyStep (s : Cpu) (h : Live s) :
    step copy s = next (put s .rcx (s.regs.get .rax)) 3 := lantern_db_size.movRegStep s h

def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

theorem scaleStep (p : Preset) (s : Cpu) (h : Live s) :
    step (scale p) s = shifted s .shl .rax (shift p) (s.regs.get .rax <<< shift p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (shift p)) = shift p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (shift p)) ≠ 0 := by cases p <;> decide
  rw [scale, step_shift_reg_nonzero .shl .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitStep (p : Preset) (s : Cpu) (h : Live s) :
    step (limit p) s =
    shifted s .shr .rcx (64 - shift p) (s.regs.get .rcx >>> (64 - shift p)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (64 - shift p)) = 64 - shift p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (64 - shift p)) ≠ 0 := by cases p <;> decide
  rw [limit, step_shift_reg_nonzero .shr .q .rcx _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Preset) (word : Val) :
    (shifted s .shr .rcx (64 - shift p) word).flags.zf = (word == 0) := by
  dsimp only [shifted, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]

theorem setMaxStep (s : Cpu) (h : Live s) :
    step setMax s = next (put s .rax (-1)) 7 := by
  simp [setMax, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, trunc_q]

theorem storeStep (s : Cpu) (h : Live s) :
    step store s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax)} 3 := by
  rw [store, step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem loadAccess (s : Cpu) :
    accessOf load s = [⟨false, s.regs.get .rdi, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem storeAccess (s : Cpu) :
    accessOf store s = [⟨true, s.regs.get .rsi, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

end Lantern.Proofs.X86_64.lantern_finalized_slot
