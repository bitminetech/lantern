import LanternProofs.DbLayout.Memory
import LanternModels.X86_64.lantern_db_layoutImage
import LanternProofs.X86_64.lantern_db_size.Execution

namespace Lantern.Proofs.X86_64.lantern_db_layout

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev load (d : Val) (n : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := d}), n⟩
abbrev store (d : Val) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := d}) (.reg .rax), 4⟩
abbrev storeFixed : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.imm 64), 7⟩
abbrev scale : Instr := ⟨.imulr .q .rax (.reg .rax) (some 104), 4⟩
abbrev addFixed : Instr := ⟨.bin .add .q (.reg .rax) (.imm 64), 4⟩
abbrev setOK := lantern_db_size.success
abbrev ret := lantern_db_size.returnInst

def program : List (Nat × Instr × List UInt8) :=
  [(0, load 0 3, [0x48, 0x8b, 0x07]),
   (3, storeFixed, [0x48, 0xc7, 0x06, 0x40, 0, 0, 0]),
   (10, store 8, [0x48, 0x89, 0x46, 0x08]),
   (14, scale, [0x48, 0x6b, 0xc0, 0x68]),
   (18, addFixed, [0x48, 0x83, 0xc0, 0x40]),
   (22, store 16, [0x48, 0x89, 0x46, 0x10]),
   (26, load 8 4, [0x48, 0x8b, 0x47, 0x08]),
   (30, store 24, [0x48, 0x89, 0x46, 0x18]),
   (34, setOK, [0x31, 0xc0]),
   (36, ret, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = bytes0.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : bytes0.size = 37 := by decide

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded bytes0 e.base
  fetch : e.fetch = fetchAt bytes0 instrAt e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (readable m a) (writable m a) e m ∧
  (∀ p, Within a.db a.extent p → ¬code e p ∧ ¬stack e p ∧
      e.authority.readable p ∧ e.authority.writable p)

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 10

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 37) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put := lantern_db_size.put
abbrev next := lantern_db_size.next

theorem loadStep (s : Cpu) (off : Val) (len : Nat) (h : Live s) :
    step (load off len) s =
      next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) :=
  lantern_db_size.movMemStep s off len h

theorem storeRegStep (s : Cpu) (off : Val) (h : Live s) :
    step (store off) s = next {s with
      mem := s.mem.writeSize .q (s.regs.get .rsi + off) (s.regs.get .rax)} 4 := by
  rw [step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem storeFixedStep (s : Cpu) (h : Live s) :
    step storeFixed s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) 64} 7 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, trunc_q]

private theorem scaleWord (x : Val) (hx : 2 * x.toNat < 2 ^ 64) :
    (Value.imulPair .q x 104).1 = x * 104 := by
  have hmsb : Value.msb .q x = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr hx
  have hnonneg : 0 ≤ (x.toNat : Int) * 104 := by omega
  have hlt : (x.toNat : Int) * 104 < 2 ^ 128 := by omega
  rw [BitVec.toNat_eq]
  unfold Value.imulPair Value.sval
  simp only [Size.bits, uval_q, BitVec.toNat_ofNat, BitVec.toNat_mul, hmsb,
    show Value.msb .q 104 = false by decide, Bool.false_eq_true, ite_false]
  change ((((x.toNat : Int) * 104 % 2 ^ 128).toNat % 2 ^ 64) % 2 ^ 64) =
    (x.toNat * 104) % 2 ^ 64
  rw [Int.emod_eq_of_lt hnonneg hlt]
  simp [Int.toNat_mul, Nat.mod_mod]

theorem scaleStep (s : Cpu) (h : Live s) (hx : 2 * (s.regs.get .rax).toNat < 2 ^ 64) :
    step scale s =
      next { put s .rax (s.regs.get .rax * 104) with
        flags := Flags.mulFlags (Value.imulOverflow .q (s.regs.get .rax) 104)
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 4 := by
  rw [step_imulr .q .rax (.reg .rax) (some 104) h (by decide) rfl]
  simp [Cpu.readOperand, getReg_q, trunc_q, Value.writeView]
  exact congrArg (s.regs.set .rax) (scaleWord _ hx)

theorem addStep (s : Cpu) (h : Live s) :
    step addFixed s =
      next { put s .rax (s.regs.get .rax + 64) with
        flags := Flags.add .q (s.regs.get .rax) 64 s.flags } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, Value.writeView, Flags.addResult]

theorem loadAccess (s : Cpu) (off : Val) (len : Nat) :
    accessOf (load off len) s = [⟨false, s.regs.get .rdi + off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem storeAccess (s : Cpu) (off : Val) :
    accessOf (store off) s = [⟨true, s.regs.get .rsi + off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem storeFixedAccess (s : Cpu) :
    accessOf storeFixed s = [⟨true, s.regs.get .rsi, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

end Lantern.Proofs.X86_64.lantern_db_layout
