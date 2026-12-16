import LanternProofs.X86_64.NodeDbEnvelope.Steps

namespace Lantern.X86_64.NodeDbEnvelope

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}

theorem putStep (ha : admitted e m a) (h : At e s i e.cpu.mem) (op : Instr)
    (dec : instrAt i = some op) (fits : i + op.len ≤ 89)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    (rd : GPR) (v : Val) (data : List DataAccess)
    (exec : ∀ t, t = step op s → At e t (i+op.len) e.cpu.mem ∧ t.regs.get rd = v ∧
      (∀ r, r ≠ rd → t.regs.get r = s.regs.get r) ∧ accessOf op s = data)
    (log : Log) (acc : List DataAccess)
    (next : ∀ t, At e t (i+op.len) e.cpu.mem → t.regs.get rd = v →
      (∀ r, r ≠ rd → t.regs.get r = s.regs.get r) → Runs e a t (ref m a) log acc) :
    Runs e a s (ref m a) ((e.base+addr i,op)::log) (data ++ acc) := by
  obtain ⟨ht,rv,other,access⟩ := exec _ rfl
  exact prepend ha h (loaded ha h) dec fits rfl nr nc nm access (next _ ht rv other)

theorem jump (ha : admitted e m a) {i : Nat} (h : At e s i e.cpu.mem) (cc : Cc)
    (disp : Val) (off : Nat) (bound : off < 89) (atOff : addr i + addr 2 + disp = addr off)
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

theorem cmpBranch (ha : admitted e m a) {i : Nat} (h : At e s i e.cpu.mem)
    (op : Instr) (dec : instrAt i = some op) (lim : i + op.len ≤ 89)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    (empty : accessOf op s = []) (x y : Nat)
    (stepEq : step op s =
      (s.setFlags (Flags.sub .q (addr x) (addr y) s.flags)).setRip (s.rip+3))
    (cc : Cc) (disp : Val) (off j : Nat) (bound : off < 89)
    (toOff : addr (i+3) + addr 2 + disp = addr off)
    (dec' : instrAt (i+3) = some ⟨.jcc cc disp,2⟩) (lim' : i+3+2 ≤ 89)
    (cond : j = if cc.eval (Flags.sub .q (addr x) (addr y) s.flags) then off else i+5)
    (log : Log) (acc : List DataAccess)
    (next : ∀ t, At e t j e.cpu.mem → t.regs = s.regs → Runs e a t (ref m a) log acc) :
    Runs e a s (ref m a) ((e.base+addr i,op)::(e.base+addr (i+3),⟨.jcc cc disp,2⟩)::log) acc := by
  obtain ⟨b,hb⟩ : ∃ b, b = step op s := ⟨_,rfl⟩
  have B : At e b (i+3) e.cpu.mem := by
    rw [hb,stepEq]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ => rfl) rfl rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step ⟨.jcc cc disp,2⟩ b := ⟨_,rfl⟩
  obtain ⟨C,regs⟩ := jump ha B cc disp off bound toOff hc
  have flags : b.flags = Flags.sub .q (addr x) (addr y) s.flags := by rw [hb,stepEq];rfl
  rw [flags,← cond] at C
  have last := next c C (regs.trans (by rw [hb,stepEq];rfl))
  have tail := prepend ha B (loaded ha B) dec' lim' hc rfl rfl rfl (items := []) rfl last
  exact prepend ha h (loaded ha h) dec lim hb nr nc nm empty tail

theorem below (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp only [ccBelow, BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem aboveEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .ae (Flags.sub .q (addr x) (addr y) f) = decide (y ≤ x) := by
  change (!Cc.eval .b _) = _
  rw [below _ _ hx hy]
  by_cases h : x < y <;> simp [h] <;> omega

theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
theorem i32Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 * 104 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i32,step_imulr .q .r10 _ (some 104) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hz
    cases g <;> first | rfl | simp at hz
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem op0 (h : s.ms = none) : step i0 s =
    (s.setReg .d .rax (Value.trunc .d 0#64)).setRip (s.rip + 5#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op5 (h : s.ms = none) : step i5 s =
    (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op8 (h : s.ms = none) : step i8 s =
    (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + 8#64))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op17 (h : s.ms = none) : step i17 s =
    (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + 16#64))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op26 (h : s.ms = none) : step i26 s =
    (s.setReg .q .r10 (s.regs.get .r8)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op36 (h : s.ms = none) : step i36 s =
    (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + 24#64))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op46 (h : s.ms = none) : step i46 s =
    (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r9 + 96#64))).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op70 (h : s.ms = none) : step i70 s =
    (s.setReg .d .r9 (Value.trunc .d 1#64)).setRip (s.rip + 6#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op12 (h : s.ms = none) : step i12 s =
    (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .r9) s.flags)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op21 (h : s.ms = none) : step i21 s =
    (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op67 (h : s.ms = none) : step i67 s =
    ((s.undefBit.snd.setFlags
              (Flags.logic .q (s.regs.get .rax ||| s.regs.get .r8) (s.oracle.bits s.oracle.cursor)
                s.flags)).setReg
          .q .rax (s.regs.get .rax ||| s.regs.get .r8)).setRip
      (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op80 (h : s.ms = none) : step i80 s =
    ((s.undefBit.snd.setFlags
              (Flags.logic .q (s.regs.get .rax ||| s.regs.get .r9) (s.oracle.bits s.oracle.cursor)
                s.flags)).setReg
          .q .rax (s.regs.get .rax ||| s.regs.get .r9)).setRip
      (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op29 (h : s.ms = none) : step i29 s =
    ((s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r9) s.flags)).setReg .q .r10
      (s.regs.get .r10 - s.regs.get .r9)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op40 (h : s.ms = none) : step i40 s =
    ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9
      (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op43 (h : s.ms = none) : step i43 s =
    ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .r10) s.flags)).setReg .q .r9
      (s.regs.get .r9 + s.regs.get .r10)).setRip (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op55 (h : s.ms = none) : step i55 s =
    ((s.setFlags (Flags.sub .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax
      (s.regs.get .rax - 1#64)).setRip (s.rip + 4#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]

theorem op50 (h : s.ms = none) : step i50 s =
    (s.undefBit.snd.setFlags (Flags.logic .q (s.regs.get .rax) (s.oracle.bits s.oracle.cursor) s.flags)).setRip
      (s.rip + 3#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,trunc_q,
    Flags.addResult,Flags.subResult]


end Lantern.X86_64.NodeDbEnvelope
