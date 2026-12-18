import LanternReference.NodeBodyItem
import LanternModels.X86_64.lantern_node_body_itemImage
import LanternProofs.X86_64.Helpers
import LanternProofs.StoreSlotDivision
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_body_item

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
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
  ⟨.mov .q (.mem {base := some .rdx, disp := addr d}) (.reg r),4⟩


abbrev load32 (dst : GPR) (off : Val) (k : Nat) : Instr :=
  ⟨.mov .d (.reg dst) (.mem {base := some .r10,disp := off}),k⟩
abbrev queryWord (off : Val) (k : Nat) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi,disp := off}),k⟩
abbrev immediate (b : BinKind) (d : GPR) (x : Word) (k : Nat) : Instr :=
  ⟨.bin b .q (.reg d) (.imm x),k⟩
abbrev condJump (cc : Cc) (delta : Word) (k : Nat) : Instr := ⟨.jcc cc delta,k⟩
abbrev jump (delta : Word) : Instr := ⟨.jmp (.rel delta),2⟩
abbrev shrink : Instr := ⟨.shift .shr .q (.reg .r11) (.imm8 2#8),4⟩
abbrev copyReg (d s : GPR) : Instr := ⟨.mov .q (.reg d) (.reg s),3⟩
abbrev bad : Instr := ⟨.mov .q (.reg .rax) (.imm (addr failure)),7⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r11),3⟩

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, load .r8 16 4, [0x4c, 0x8b, 0x47, 0x10]),
   (4, load .r9 8 4, [0x4c, 0x8b, 0x4f, 0x08]),
   (8, immediate .cmp .r8 184 7, [0x49, 0x81, 0xf8, 0xb8, 0x00, 0x00, 0x00]),
   (15, condJump .b 260 6, [0x0f, 0x82, 0x04, 0x01, 0x00, 0x00]),
   (21, copyReg .r10 .rdi, [0x49, 0x89, 0xfa]),
   (24, binReg .add .r10 .r9, [0x4d, 0x01, 0xca]),
   (27, load32 .rax 0 3, [0x41, 0x8b, 0x02]),
   (30, binReg .cmp .r8 .rax, [0x49, 0x39, 0xc0]),
   (33, condJump .b 242 6, [0x0f, 0x82, 0xf2, 0x00, 0x00, 0x00]),
   (39, binReg .sub .r8 .rax, [0x49, 0x29, 0xc0]),
   (42, immediate .cmp .r8 88 4, [0x49, 0x83, 0xf8, 0x58]),
   (46, condJump .b 229 6, [0x0f, 0x82, 0xe5, 0x00, 0x00, 0x00]),
   (52, binReg .add .r9 .rax, [0x49, 0x01, 0xc1]),
   (55, copyReg .r10 .rdi, [0x49, 0x89, 0xfa]),
   (58, binReg .add .r10 .r9, [0x4d, 0x01, 0xca]),
   (61, load32 .rax 80 4, [0x41, 0x8b, 0x42, 0x50]),
   (65, binReg .cmp .r8 .rax, [0x49, 0x39, 0xc0]),
   (68, condJump .b 207 6, [0x0f, 0x82, 0xcf, 0x00, 0x00, 0x00]),
   (74, binReg .add .r9 .rax, [0x49, 0x01, 0xc1]),
   (77, binReg .sub .r8 .rax, [0x49, 0x29, 0xc0]),
   (80, immediate .cmp .r8 216 7, [0x49, 0x81, 0xf8, 0xd8, 0x00, 0x00, 0x00]),
   (87, condJump .b 188 6, [0x0f, 0x82, 0xbc, 0x00, 0x00, 0x00]),
   (93, queryWord 0 3, [0x48, 0x8b, 0x0e]),
   (96, copyReg .r10 .rdi, [0x49, 0x89, 0xfa]),
   (99, binReg .add .r10 .r9, [0x4d, 0x01, 0xca]),
   (102, binReg .add .r10 .rcx, [0x49, 0x01, 0xca]),
   (105, load32 .r11 204 7, [0x45, 0x8b, 0x9a, 0xcc, 0x00, 0x00, 0x00]),
   (112, load32 .rax 208 7, [0x41, 0x8b, 0x82, 0xd0, 0x00, 0x00, 0x00]),
   (119, binReg .cmp .rax .r11, [0x4c, 0x39, 0xd8]),
   (122, condJump .b 153 6, [0x0f, 0x82, 0x99, 0x00, 0x00, 0x00]),
   (128, binReg .cmp .r8 .rax, [0x49, 0x39, 0xc0]),
   (131, condJump .b 144 6, [0x0f, 0x82, 0x90, 0x00, 0x00, 0x00]),
   (137, copyReg .r8 .rax, [0x49, 0x89, 0xc0]),
   (140, binReg .sub .r8 .r11, [0x4d, 0x29, 0xd8]),
   (143, binReg .add .r9 .r11, [0x4d, 0x01, 0xd9]),
   (146, binReg .test .r8 .r8, [0x4d, 0x85, 0xc0]),
   (149, condJump .e 107 2, [0x74, 0x6b]),
   (151, immediate .cmp .r8 4 4, [0x49, 0x83, 0xf8, 0x04]),
   (155, condJump .b 124 2, [0x72, 0x7c]),
   (157, copyReg .r10 .rdi, [0x49, 0x89, 0xfa]),
   (160, binReg .add .r10 .r9, [0x4d, 0x01, 0xca]),
   (163, load32 .rax 0 3, [0x41, 0x8b, 0x02]),
   (166, binReg .cmp .r8 .rax, [0x49, 0x39, 0xc0]),
   (169, condJump .b 110 2, [0x72, 0x6e]),
   (171, copyReg .r11 .rax, [0x49, 0x89, 0xc3]),
   (174, shrink, [0x49, 0xc1, 0xeb, 0x02]),
   (178, binReg .test .r11 .r11, [0x4d, 0x85, 0xdb]),
   (181, condJump .e 98 2, [0x74, 0x62]),
   (183, copyReg .rcx .r11, [0x4c, 0x89, 0xd9]),
   (186, binReg .add .rcx .rcx, [0x48, 0x01, 0xc9]),
   (189, binReg .add .rcx .rcx, [0x48, 0x01, 0xc9]),
   (192, binReg .cmp .rcx .rax, [0x48, 0x39, 0xc1]),
   (195, condJump .b 84 2, [0x72, 0x54]),
   (197, queryWord 8 4, [0x48, 0x8b, 0x4e, 0x08]),
   (201, binReg .cmp .rcx .r11, [0x4c, 0x39, 0xd9]),
   (204, condJump .ae 55 2, [0x73, 0x37]),
   (206, binReg .add .r10 .rcx, [0x49, 0x01, 0xca]),
   (209, binReg .add .r10 .rcx, [0x49, 0x01, 0xca]),
   (212, binReg .add .r10 .rcx, [0x49, 0x01, 0xca]),
   (215, binReg .add .r10 .rcx, [0x49, 0x01, 0xca]),
   (218, load32 .rax 0 3, [0x41, 0x8b, 0x02]),
   (221, immediate .add .rcx 1 4, [0x48, 0x83, 0xc1, 0x01]),
   (225, copyReg .rsi .r8, [0x4c, 0x89, 0xc6]),
   (228, binReg .cmp .rcx .r11, [0x4c, 0x39, 0xd9]),
   (231, condJump .ae 4 2, [0x73, 0x04]),
   (233, load32 .rsi 4 4, [0x41, 0x8b, 0x72, 0x04]),
   (237, binReg .cmp .rsi .rax, [0x48, 0x39, 0xc6]),
   (240, condJump .b 39 2, [0x72, 0x27]),
   (242, binReg .cmp .r8 .rsi, [0x49, 0x39, 0xf0]),
   (245, condJump .b 34 2, [0x72, 0x22]),
   (247, binReg .add .r9 .rax, [0x49, 0x01, 0xc1]),
   (250, binReg .sub .rsi .rax, [0x48, 0x29, 0xc6]),
   (253, copyReg .r8 .rsi, [0x49, 0x89, 0xf0]),
   (256, jump 9, [0xeb, 0x09]),
   (258, clear .r11, [0x45, 0x31, 0xdb]),
   (261, clear .r9, [0x45, 0x31, 0xc9]),
   (264, clear .r8, [0x45, 0x31, 0xc0]),
   (267, publish, [0x4c, 0x89, 0x1a]),
   (270, storeWord .r9 8, [0x4c, 0x89, 0x4a, 0x08]),
   (274, storeWord .r8 16, [0x4c, 0x89, 0x42, 0x10]),
   (278, zero .rax, [0x31, 0xc0]),
   (280, retInst, [0xc3]),
   (281, bad, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (288, retInst, [0xc3])]

def bytes : Preset → ByteArray
  | .mainnet => lantern_node_body_item.bytes0
  | .minimal => lantern_node_body_item.bytes0

theorem size (p : Preset) : (bytes p).size = 289 := by cases p <;> decide
theorem encodingMatches (p : Preset) :
    (program p).flatMap (fun row => row.2.2) = (bytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  (((program p).find? fun row => row.1 == off).map fun row => row.2.1)

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = (bytes p).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (bytes p) e.base
  fetch : e.fetch = fetchAt (bytes p) (instrAt p) e.base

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

def stepBound (_ : Memory) (_ : Args) : Nat := 84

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
    step publish s = next {s with mem := s.mem.writeSize .q (get s .rdx) (get s .r11)} 3 := by
  rw [step_mov_mem_reg .q _ .r11 h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem returnStep (s : Cpu) (h : Live s) (ret : Word)
    (hr : s.mem.readSize .q (get s .rsp) = ret) (hc : canonical ret = true) :
    step retInst s = {put s .rsp (get s .rsp + 8) with rip := ret} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [Cpu.readMem, hr, Cpu.setReg, Value.writeView]


end Lantern.Proofs.X86_64.lantern_node_body_item
