import LanternProofs.X86_64.DbDiffer.Ready

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem op0 (h : s.ms = none) : step i0 s =
    (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op3 (h : s.ms = none) : step i3 s =
    (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdx + 8#64))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op7 (h : s.ms = none) : step i7 s =
    (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdx + 16#64))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op15 (h : s.ms = none) : step i15 s =
    (s.setReg .q .r10 (s.regs.get .rdx + 8#64)).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op19 (h : s.ms = none) : step i19 s =
    (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op24 (h : s.ms = none) : step i24 s =
    (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rdx))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op28 (h : s.ms = none) : step i28 s =
    ((s.undefBit.snd.setFlags
              (Flags.logic .q
                (s.regs.get .rax ^^^ s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rdx))
                (s.oracle.bits s.oracle.cursor) s.flags)).setReg
          .q .rax
          (s.regs.get .rax ^^^ s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rdx))).setRip
      (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op46 (h : s.ms = none) : step i46 s =
    ((s.undefBit.snd.setFlags
              (Flags.logic .b
                (Value.trunc .b
                  (s.getReg .b .r11 ^^^ s.mem.readSize .b (s.regs.get .rdi + s.regs.get .rdx)))
                (s.oracle.bits s.oracle.cursor) s.flags)).setReg
          .b .r11
          (Value.trunc .b
            (s.getReg .b .r11 ^^^ s.mem.readSize .b (s.regs.get .rdi + s.regs.get .rdx)))).setRip
      (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op50 (h : s.ms = none) : step i50 s =
    ((s.undefBit.snd.setFlags
              (Flags.logic .q (s.regs.get .rax ||| s.regs.get .r11) (s.oracle.bits s.oracle.cursor)
                s.flags)).setReg
          .q .rax (s.regs.get .rax ||| s.regs.get .r11)).setRip
      (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op53 (h : s.ms = none) : step i53 s =
    ((s.setFlags (Flags.add .q (s.regs.get .rdx) (1#64) s.flags)).setReg .q .rdx
          (s.regs.get .rdx + 1#64)).setRip
      (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op67 (h : s.ms = none) : step i67 s =
    (s.undefBit.snd.setFlags (Flags.logic .q (s.regs.get .rax) (s.oracle.bits s.oracle.cursor) s.flags)).setRip
      (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op70 (h : s.ms = none) : step i70 s =
    (s.setReg .b .rax (if Cc.ne.eval s.flags = true then 1#64 else 0#64)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op73 (h : s.ms = none) : step i73 s =
    (s.setReg .d .rax (Value.zext .b (s.getReg .b .rax))).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op41 (h : s.ms = none) : step i41 s =
    (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r8) s.flags)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op57 (h : s.ms = none) : step i57 s =
    (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r9) s.flags)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op62 (h : s.ms = none) : step i62 s =
    (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r10) s.flags)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem readByte (mem : Mem) (p : Val) :
    mem.readSize .b p = (mem.read p).zeroExtend 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

theorem lowXor (x y : BitVec 8) :
    Value.writeView .b (x.zeroExtend 64)
      (Value.trunc .b (Value.trunc .b (x.zeroExtend 64) ^^^ y.zeroExtend 64)) =
    x.zeroExtend 64 ^^^ y.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((x.zeroExtend 64) &&& ~~~Size.mask .b) ||| Value.trunc .b
    (Value.trunc .b (Value.trunc .b (x.zeroExtend 64) ^^^ y.zeroExtend 64))).getLsbD i = _
  rw [Value.merge_getLsbD]
  by_cases hb : i < 8
  · have mask : Size.b.mask[i] = true := by
      have f : ∀ j : Fin 8, Size.b.mask[j.val]'(Nat.lt_trans j.isLt (by decide : 8 < 64)) = true := by decide
      exact f ⟨i,hb⟩
    simp [Size.bits,hb,Value.trunc,hi,mask]
  · simp [Size.bits,hb,BitVec.getLsbD_of_ge x i (by omega),BitVec.getLsbD_of_ge y i (by omega)]

theorem jump (ha : admitted e m a) {i : Nat} (h : At e s i e.cpu.mem) (cc : Cc)
    (disp : Val) (off : Nat) (bound : off < 82) (atOff : addr i + addr 2 + disp = addr off)
    {t : Cpu} (ht : t = step ⟨.jcc cc disp,2⟩ s) :
    At e t (if cc.eval s.flags then off else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + disp = e.base + addr off := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (addr i),atOff]
  have canon : canonical (s.rip + addr 2 + disp) = true := by
    rw [dest]
    exact ((loaded ha h).2 ⟨off,by rw [bodySize];exact bound⟩).1
  rw [ht,step_jcc cc _ h.live (fun _ => canon)]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
  split <;> rfl

end Lantern.X86_64.DbDiffer
