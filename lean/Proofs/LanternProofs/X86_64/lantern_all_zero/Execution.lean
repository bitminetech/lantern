import X86.Theorems
import LanternReference.AllZero
import LanternModels.X86_64.lantern_all_zeroImage
import LanternProofs.X86_64.Helpers

namespace Lantern.Proofs.X86_64.lantern_all_zero

set_option linter.unusedSimpArgs false

open X86 Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev iLoad : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
abbrev iZero : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev iCount : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
abbrev iExit : Instr := ⟨.jcc .e 10, 2⟩
abbrev iOr : Instr := ⟨.bin .or .b (.reg .rax) (.mem { base := some .rdi }), 2⟩
abbrev iInc : Instr := ⟨.un .inc .q (.reg .rdi), 3⟩
abbrev iDec : Instr := ⟨.un .dec .q (.reg .rsi), 3⟩
abbrev iBack : Instr := ⟨.jmp (.rel (-15)), 2⟩
abbrev iTest : Instr := ⟨.bin .test .b (.reg .rax) (.reg .rax), 2⟩
abbrev iSet : Instr := ⟨.setcc .e (.reg .rax), 3⟩
abbrev iStore : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
abbrev iRet : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, iLoad, [0x48, 0x8b, 0x36]), (3, iZero, [0x31, 0xc0]),
   (5, iCount, [0x48, 0x85, 0xf6]), (8, iExit, [0x74, 0x0a]),
   (10, iOr, [0x0a, 0x07]), (12, iInc, [0x48, 0xff, 0xc7]),
   (15, iDec, [0x48, 0xff, 0xce]), (18, iBack, [0xeb, 0xf1]),
   (20, iTest, [0x84, 0xc0]), (22, iSet, [0x0f, 0x94, 0xc0]),
   (25, iStore, [0x48, 0x89, 0x02]), (28, iZero, [0x31, 0xc0]),
   (30, iRet, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = bytes0.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : bytes0.size = 31 := by decide

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded bytes0 e.base
  fetch : e.fetch = fetchAt bytes0 instrAt e.base

abbrev Admit (e : Env) (m : Memory) (a : Args) :=
  Match e ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := Admit
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (m : Memory) (a : Args) : Nat := 6 * count m a + 9

theorem fetch {e : Env} (hm : Match e) {s : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 31) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }
abbrev byte (b : BitVec 8) : Val := b.setWidth 64

private theorem truncateByte (b : BitVec 8) : Value.trunc .b (byte b) = byte b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hb : i < 8
  · simp [Value.trunc, Size.bits, hb]
  · simp [Value.trunc, Size.bits, BitVec.getLsbD_of_ge b i (Nat.le_of_not_gt hb)]

private theorem writeByte (a b : BitVec 8) : Value.writeView .b (byte a) (byte b) = byte b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((byte a &&& ~~~Size.mask .b) ||| Value.trunc .b (byte b)).getLsbD i = _
  rw [Value.merge_getLsbD]
  by_cases hb : i < 8
  · simp [Size.bits, hb]
  · simp [Size.bits, hb, BitVec.getLsbD_of_ge a i (Nat.le_of_not_gt hb), BitVec.getLsbD_of_ge b i (Nat.le_of_not_gt hb)]

private theorem readByte (m : Mem) (a : Val) :
    m.readSize .b a = byte (m.read a) := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

def logic (s : Cpu) (sz : Size) (value : Val) : Cpu :=
  { s with
    flags := Flags.logic sz value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 } }

theorem load (s : Cpu) (h : Live s) :
    step iLoad s = next (put s .rsi (s.mem.readSize .q (s.regs.get .rsi))) 3 := by
  rw [step_mov_reg_mem .q .rsi _ h rfl]
  simp [Ea.addr, Ea.offset]

theorem clear (s : Cpu) (h : Live s) :
    step iZero s = next (put (logic s .d 0) .rax 0) 2 := by
  rw [step_xor_reg_reg .d .rax .rax h]
  simp [logic, Value.trunc, Value.writeView]

theorem countTest (s : Cpu) (h : Live s) :
    step iCount s = next (logic s .q (s.regs.get .rsi)) 3 := by
  rw [step_test_reg_reg .q .rsi .rsi h]
  simp [logic, getReg_q, trunc_q]

theorem exit (s : Cpu) (h : Live s)
    (hc : s.flags.zf = true → canonical (s.rip + 2 + 10) = true) :
    step iExit s = next s (if s.flags.zf then 12 else 2) := by
  rw [step_jcc .e 10 (len := 2) h (fun hz => hc (by simpa [Cc.eval] using hz))]
  cases hzf : s.flags.zf <;> simp [Cc.eval, hzf, Cpu.setRip, BitVec.add_assoc]

theorem accOr (s : Cpu) (h : Live s) (a : BitVec 8) (ha : s.regs.get .rax = byte a) :
    let v := byte (a ||| s.mem.read (s.regs.get .rdi))
    step iOr s = next (put (logic s .b v) .rax v) 2 := by
  dsimp only
  rw [step_or_reg_op .b .rax false _ h rfl]
  simp [logic, Cpu.getReg, Cpu.readOperand, Ea.addr, Ea.offset, Cpu.readMem, readByte, ha,
    truncateByte, ← BitVec.setWidth_or, writeByte]

theorem inc (s : Cpu) (h : Live s) :
    step iInc s =
      next { put s .rdi (s.regs.get .rdi + 1) with flags := Flags.inc .q (s.regs.get .rdi) s.flags } 3 := by
  rw [step_inc_reg .q .rdi h]
  simp [getReg_q, Flags.addResult, trunc_q]

theorem dec (s : Cpu) (h : Live s) :
    step iDec s =
      next { put s .rsi (s.regs.get .rsi - 1) with flags := Flags.dec .q (s.regs.get .rsi) s.flags } 3 := by
  rw [step_dec_reg .q .rsi h]
  simp [getReg_q, Flags.subResult, trunc_q]

theorem back (s : Cpu) (h : Live s)
    (hc : canonical (s.rip + 2 + (-15)) = true) :
    step iBack s = next s (-13) := by
  rw [step_jmp_rel (-15) (len := 2) h hc]
  simp [BitVec.add_assoc]

theorem accTest (s : Cpu) (h : Live s) (a : BitVec 8) (ha : s.regs.get .rax = byte a) :
    step iTest s = next (logic s .b (byte a)) 2 := by
  rw [step_test_reg_reg .b .rax .rax h]
  simp [logic, Cpu.getReg, ha, truncateByte]

theorem accFlag (s : Cpu) (h : Live s) (a : BitVec 8) (ha : s.regs.get .rax = byte a) :
    step iSet s = next (put s .rax (if s.flags.zf then 1 else 0)) 3 := by
  have hset : step iSet s = next (put s .rax (Value.writeView .b (s.regs.get .rax)
      (if s.flags.zf then 1 else 0))) 3 := by
    unfold step
    rw [stopped_of_live h]
    rfl
  rw [hset, ha]
  cases s.flags.zf
  · change next (put s .rax (Value.writeView .b (byte a) (byte 0))) 3 = next (put s .rax (byte 0)) 3
    rw [writeByte]
  · change next (put s .rax (Value.writeView .b (byte a) (byte 1))) 3 = next (put s .rax (byte 1)) 3
    rw [writeByte]

theorem store (s : Cpu) (h : Live s) :
    step iStore s = next { s with mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax) } 3 := by
  rw [step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem ret (s : Cpu) (h : Live s) (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step iRet s =
      { put s .rsp (s.regs.get .rsp + 8) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

theorem countZero (s : Cpu) (v : Val) :
    (logic s .q v).flags.zf = decide (v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [logic, Flags.logic, Flags.fromResult, Value.isZero]

theorem accZero (s : Cpu) (v : BitVec 8) :
    (logic s .b (byte v)).flags.zf = decide (v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [logic, Flags.logic, Flags.fromResult, Value.isZero, truncateByte, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    simpa using congrArg (BitVec.setWidth 8) h
  · intro h
    rw [h]
    rfl

end Lantern.Proofs.X86_64.lantern_all_zero
