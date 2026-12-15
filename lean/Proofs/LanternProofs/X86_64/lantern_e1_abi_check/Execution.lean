import LanternProofs.E1AbiCheckStores
import LanternModels.X86_64.lantern_e1_abi_checkImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_e1_abi_check

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.E1AbiCheck
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

abbrev fromView (off : Word) : Operand := .mem {base := some .rdi, disp := off}
abbrev zero (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g), 2⟩
abbrev load (g : GPR) (off : Word) (len : Nat) : Instr := ⟨.mov .q (.reg g) (fromView off), len⟩
abbrev binReg (b : BinKind) (d s : GPR) : Instr := ⟨.bin b .q (.reg d) (.reg s), 3⟩
abbrev binImm (b : BinKind) (d : GPR) (x : Word) : Instr := ⟨.bin b .q (.reg d) (.imm x), 4⟩
abbrev branch (c : Cc) (delta : Word) : Instr := ⟨.jcc c delta, 2⟩
abbrev retInst : Instr := ⟨.ret, 1⟩
abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
abbrev storeWord (r : GPR) (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi, disp := addr d}) (.reg r),4⟩


abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx),3⟩
abbrev literal (v : Word) : Instr := ⟨.mov .q (.reg .rdx) (.imm v),10⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, zero .rcx, [0x31, 0xc9]),
   (2, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (5, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (8, load .rax 8 4, [0x48, 0x8b, 0x47, 0x08]),
   (12, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (15, load .rax 16 4, [0x48, 0x8b, 0x47, 0x10]),
   (19, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (22, load .rax 24 4, [0x48, 0x8b, 0x47, 0x18]),
   (26, literal (addr (40960*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa0]),
   (36, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (39, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (42, load .rax 32 4, [0x48, 0x8b, 0x47, 0x20]),
   (46, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (49, load .rax 40 4, [0x48, 0x8b, 0x47, 0x28]),
   (53, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (56, load .rax 48 4, [0x48, 0x8b, 0x47, 0x30]),
   (60, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (63, load .rax 56 4, [0x48, 0x8b, 0x47, 0x38]),
   (67, literal (addr (1*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00]),
   (77, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (80, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (83, load .rax 64 4, [0x48, 0x8b, 0x47, 0x40]),
   (87, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (90, load .rax 72 4, [0x48, 0x8b, 0x47, 0x48]),
   (94, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (97, load .rax 80 4, [0x48, 0x8b, 0x47, 0x50]),
   (101, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (104, load .rax 88 4, [0x48, 0x8b, 0x47, 0x58]),
   (108, literal (addr (16385*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x40]),
   (118, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (121, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (124, load .rax 96 4, [0x48, 0x8b, 0x47, 0x60]),
   (128, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (131, load .rax 104 4, [0x48, 0x8b, 0x47, 0x68]),
   (135, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (138, load .rax 112 4, [0x48, 0x8b, 0x47, 0x70]),
   (142, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (145, load .rax 120 4, [0x48, 0x8b, 0x47, 0x78]),
   (149, literal (addr (32769*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x80]),
   (159, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (162, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (165, load .rax 128 7, [0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00]),
   (172, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (175, load .rax 136 7, [0x48, 0x8b, 0x87, 0x88, 0x00, 0x00, 0x00]),
   (182, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (185, load .rax 144 7, [0x48, 0x8b, 0x87, 0x90, 0x00, 0x00, 0x00]),
   (192, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (195, load .rax 152 7, [0x48, 0x8b, 0x87, 0x98, 0x00, 0x00, 0x00]),
   (202, literal (addr (2*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00]),
   (212, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (215, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (218, load .rax 160 7, [0x48, 0x8b, 0x87, 0xa0, 0x00, 0x00, 0x00]),
   (225, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (228, load .rax 168 7, [0x48, 0x8b, 0x87, 0xa8, 0x00, 0x00, 0x00]),
   (235, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (238, load .rax 176 7, [0x48, 0x8b, 0x87, 0xb0, 0x00, 0x00, 0x00]),
   (245, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (248, load .rax 184 7, [0x48, 0x8b, 0x87, 0xb8, 0x00, 0x00, 0x00]),
   (255, literal (addr (12288*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x30]),
   (265, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (268, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (271, load .rax 240 7, [0x48, 0x8b, 0x87, 0xf0, 0x00, 0x00, 0x00]),
   (278, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (281, load .rax 248 7, [0x48, 0x8b, 0x87, 0xf8, 0x00, 0x00, 0x00]),
   (288, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (291, load .rax 256 7, [0x48, 0x8b, 0x87, 0x00, 0x01, 0x00, 0x00]),
   (298, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (301, load .rax 264 7, [0x48, 0x8b, 0x87, 0x08, 0x01, 0x00, 0x00]),
   (308, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (311, load .rax 272 7, [0x48, 0x8b, 0x87, 0x10, 0x01, 0x00, 0x00]),
   (318, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (321, load .rax 280 7, [0x48, 0x8b, 0x87, 0x18, 0x01, 0x00, 0x00]),
   (328, literal (addr (8192*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20]),
   (338, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (341, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (344, load .rax 320 7, [0x48, 0x8b, 0x87, 0x40, 0x01, 0x00, 0x00]),
   (351, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (354, load .rax 328 7, [0x48, 0x8b, 0x87, 0x48, 0x01, 0x00, 0x00]),
   (361, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (364, load .rax 336 7, [0x48, 0x8b, 0x87, 0x50, 0x01, 0x00, 0x00]),
   (371, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (374, load .rax 344 7, [0x48, 0x8b, 0x87, 0x58, 0x01, 0x00, 0x00]),
   (381, literal (addr (2048*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08]),
   (391, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (394, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (397, load .rax 360 7, [0x48, 0x8b, 0x87, 0x68, 0x01, 0x00, 0x00]),
   (404, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (407, load .rax 368 7, [0x48, 0x8b, 0x87, 0x70, 0x01, 0x00, 0x00]),
   (414, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (417, load .rax 376 7, [0x48, 0x8b, 0x87, 0x78, 0x01, 0x00, 0x00]),
   (424, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (427, load .rax 384 7, [0x48, 0x8b, 0x87, 0x80, 0x01, 0x00, 0x00]),
   (434, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (437, load .rax 392 7, [0x48, 0x8b, 0x87, 0x88, 0x01, 0x00, 0x00]),
   (444, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (447, load .rax 400 7, [0x48, 0x8b, 0x87, 0x90, 0x01, 0x00, 0x00]),
   (454, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (457, load .rax 408 7, [0x48, 0x8b, 0x87, 0x98, 0x01, 0x00, 0x00]),
   (464, literal (addr (24576*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x60]),
   (474, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (477, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (480, load .rax 512 7, [0x48, 0x8b, 0x87, 0x00, 0x02, 0x00, 0x00]),
   (487, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (490, load .rax 520 7, [0x48, 0x8b, 0x87, 0x08, 0x02, 0x00, 0x00]),
   (497, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (500, load .rax 528 7, [0x48, 0x8b, 0x87, 0x10, 0x02, 0x00, 0x00]),
   (507, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (510, load .rax 536 7, [0x48, 0x8b, 0x87, 0x18, 0x02, 0x00, 0x00]),
   (517, literal (addr (2048*2^48)), [0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08]),
   (527, binReg .sub .rax .rdx, [0x48, 0x29, 0xd0]),
   (530, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (533, load .rax 552 7, [0x48, 0x8b, 0x87, 0x28, 0x02, 0x00, 0x00]),
   (540, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (543, load .rax 560 7, [0x48, 0x8b, 0x87, 0x30, 0x02, 0x00, 0x00]),
   (550, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (553, load .rax 568 7, [0x48, 0x8b, 0x87, 0x38, 0x02, 0x00, 0x00]),
   (560, binReg .or .rcx .rax, [0x48, 0x09, 0xc1]),
   (563, zero .rdx, [0x31, 0xd2]),
   (565, binImm .cmp .rcx 0, [0x48, 0x83, 0xf9, 0x00]),
   (569, branch .ne 4, [0x75, 0x04]),
   (571, binImm .add .rdx 1, [0x48, 0x83, 0xc2, 0x01]),
   (575, publish, [0x48, 0x89, 0x16]),
   (578, zero .rax, [0x31, 0xc0]),
   (580, retInst, [0xc3])]

def bytes := lantern_e1_abi_check.bytes0

theorem size : (bytes).size = 581 := by decide
theorem encodingMatches :
    (program).flatMap (fun row => row.2.2) = (bytes).data.toList := by decide

def instrAt (off : Nat) : Option Instr :=
  (((program).find? fun row => row.1 == off).map fun row => row.2.1)

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = (bytes).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (bytes) e.base
  fetch : e.fetch = fetchAt (bytes) (instrAt) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 192

abbrev get (s : Cpu) (g : GPR) : Word := s.regs.get g
abbrev put (s : Cpu) (r : GPR) (v : Word) : Cpu := {s with regs := s.regs.set r v}
abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}

def xorZero (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2

theorem zeroStep (s : Cpu) (g : GPR) (h : Live s) : step (zero g) s = xorZero s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorZero, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

def xorClear (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

theorem clearStep (s : Cpu) (g : GPR) (h : Live s) : step (clear g) s = xorClear s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorClear, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem loadStep (s : Cpu) (d : GPR) (off : Word) (k : Nat) (h : Live s) :
    step (load d off k) s = next (put s d (s.mem.readSize .q (get s .rdi + off))) k := by
  rw [step_mov_reg_mem .q d _ h rfl]
  simp [fromView, Ea.addr, Ea.offset, Value.writeView]

def subResult (s : Cpu) (d : GPR) (x : Word) (k : Nat) : Cpu :=
  next {put s d (get s d - x) with flags := Flags.sub .q (get s d) x s.flags} k

def addResult (s : Cpu) (d : GPR) (x : Word) (k : Nat) : Cpu :=
  next {put s d (get s d + x) with flags := Flags.add .q (get s d) x s.flags} k

theorem subStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .sub d r) s = subResult s d (get s r) 3 := by
  rw [step_sub_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (binReg .add d r) s = addResult s d (get s r) 3 := by
  rw [step_add_reg_reg _ _ _ h, getReg_q, getReg_q]
  simp [addResult, Flags.addResult, Value.writeView]

theorem carryFlag (x y : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem notZeroFlag (x y : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q x y f) = Bool.not ((x - y) == 0) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q]

theorem publishStep (s : Cpu) (h : Live s) :
    step publish s = next {s with mem := s.mem.writeSize .q (get s .rsi) (get s .rdx)} 3 := by
  rw [step_mov_mem_reg .q _ .rdx h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]


end Lantern.Proofs.X86_64.lantern_e1_abi_check
