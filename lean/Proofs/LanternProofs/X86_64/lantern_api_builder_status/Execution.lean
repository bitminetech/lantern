import LanternReference.ApiBuilderStatus
import LanternModels.X86_64.lantern_api_builder_statusImage
import LanternProofs.X86_64.Helpers
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_api_builder_status

open X86 Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_api_builder_status
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev load (dst base : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem {base := some base, disp}), len⟩
abbrev withdraw : Instr := load .rcx .rdi 88 4
abbrev deposit : Instr := load .r8 .rdi 80 4
abbrev finalized : Instr := load .r9 .rsi 0 3
abbrev clear : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
abbrev compareEpoch : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩
abbrev markActive : Instr := ⟨.setcc .b (.reg .rax), 3⟩
abbrev loadExited : Instr := ⟨.mov .d (.reg .r8) (.imm 2), 6⟩
abbrev compareExit : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩
abbrev chooseStatus : Instr := ⟨.cmov .ne .q .rax (.reg .r8), 4⟩
abbrev publish : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, withdraw, [0x48, 0x8b, 0x4f, 0x58]),
   (4, deposit, [0x4c, 0x8b, 0x47, 0x50]),
   (8, finalized, [0x4c, 0x8b, 0x0e]),
   (11, clear, [0xb8, 0, 0, 0, 0]),
   (16, compareEpoch, [0x4d, 0x39, 0xc8]),
   (19, markActive, [0x0f, 0x92, 0xc0]),
   (22, loadExited, [0x41, 0xb8, 2, 0, 0, 0]),
   (28, compareExit, [0x48, 0x83, 0xf9, 0xff]),
   (32, chooseStatus, [0x49, 0x0f, 0x45, 0xc0]),
   (36, publish, [0x48, 0x89, 0x02]),
   (39, success, [0x31, 0xc0]),
   (41, returnInst, [0xc3])]

def image : ByteArray := bytes0

theorem encodingMatches : program.flatMap (fun row => row.2.2) = image.data.toList := by decide

def instrAt (off : Nat) : Option Instr :=
  ((program.find? fun row => row.1 == off).map fun row => row.2.1)

def path (e : Env) : List (Val × Instr) :=
  program.map fun row => (e.base + addr row.1, row.2.1)

def readAccess (p : Nat) : DataAccess := ⟨false, addr p, 8⟩

def reads (a : Args) : List DataAccess :=
  [readAccess (a.builder + withdrawableOffset), readAccess (a.builder + depositOffset),
   readAccess a.epoch]

def writes (a : Args) : List DataAccess := [⟨true, addr a.out, 8⟩]
def returnRead (e : Env) : DataAccess := ⟨false, e.cpu.regs.get .rsp, 8⟩

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = image.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded image e.base
  fetch : e.fetch = fetchAt image instrAt e.base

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

def stepBound (_ : Memory) (_ : Args) : Nat := 12

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
abbrev next (s : Cpu) (k : Val) : Cpu := {s with rip := s.rip + k}

theorem loadStep (s : Cpu) (r b : GPR) (d : Val) (k : Nat) (live : Live s) :
    step (load r b d k) s = next (put s r (s.mem.readSize .q (s.regs.get b + d))) (addr k) := by
  rw [step_mov_reg_mem .q r _ live rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem clearStep (s : Cpu) (h : Live s) : step clear s = next (put s .rax 0) 5 := by
  rw [step_mov_reg_imm .d .rax _ h]
  rfl

theorem compareEpochStep (s : Cpu) (h : Live s) :
    step compareEpoch s =
      next {s with flags := Flags.sub .q (s.regs.get .r8) (s.regs.get .r9) s.flags} 3 := by
  rw [step_cmp_reg_reg .q .r8 .r9 h, getReg_q, getReg_q]
  rfl

theorem activeFlag (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem markStep (s : Cpu) (h : Live s) (zero : s.regs.get .rax = 0) :
    step markActive s = next (put s .rax (if Cc.b.eval s.flags then 1 else 0)) 3 := by
  rw [step_setcc_reg .b .rax h, zero]
  cases Cc.b.eval s.flags <;> rfl

theorem exitedStep (s : Cpu) (h : Live s) : step loadExited s = next (put s .r8 2) 6 := by
  rw [step_mov_reg_imm .d .r8 _ h]
  rfl

theorem compareExitStep (s : Cpu) (h : Live s) :
    step compareExit s = next {s with flags := Flags.sub .q (s.regs.get .rcx) (-1) s.flags} 4 := by
  rw [step_cmp_reg_imm .q .rcx _ h, getReg_q, trunc_q]
  rfl

theorem exitFlag (x : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q x (-1) f) = decide (x ≠ -1) := by
  have hz : (x - 18446744073709551615#64 == 0#64) =
      decide (x = 18446744073709551615#64) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    bv_omega
  have hflag : (Flags.sub .q x (-1) f).zf = decide (x = 18446744073709551615#64) := by
    simpa only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q,
      show (-1 : Val) = 18446744073709551615#64 by decide,
      show (0 : Val) = 0#64 by rfl] using hz
  change Bool.not (Flags.sub .q x (-1) f).zf = _
  rw [hflag, show (-1 : Val) = 18446744073709551615#64 by decide]
  by_cases hx : x = 18446744073709551615#64 <;> simp [hx]

theorem chooseStep (s : Cpu) (h : Live s) :
    step chooseStatus s =
      next (put s .rax (if Cc.ne.eval s.flags then s.regs.get .r8 else s.regs.get .rax)) 4 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, chooseStatus, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setReg, Cpu.setRip, getReg_q, Value.writeView]

theorem publishStep (s : Cpu) (h : Live s) :
    step publish s =
      next {s with mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax)} 3 := by
  rw [step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

def ok (s : Cpu) : Cpu :=
  next {put s .rax 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2

theorem successStep (s : Cpu) (h : Live s) : step success s = ok s := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, ok, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

def returned (s : Cpu) (ret : Val) : Cpu :=
  {put s .rsp (s.regs.get .rsp + 8) with rip := ret}

theorem returnStep (s : Cpu) (h : Live s) (ret : Val)
    (hr : s.mem.readSize .q (s.regs.get .rsp) = ret) (hc : canonical ret = true) :
    step returnInst s = returned s ret := by
  rw [step_ret_taken h (by simpa [Cpu.readMem, hr] using hc)]
  simp [returned, Cpu.readMem, hr, Cpu.setReg, Value.writeView]

end Lantern.Proofs.X86_64.lantern_api_builder_status
