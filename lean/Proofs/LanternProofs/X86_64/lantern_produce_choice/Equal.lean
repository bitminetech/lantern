import LanternProofs.ProduceChoiceWords
import LanternReference.ProduceChoice
import LanternModels.X86_64.lantern_produce_choiceImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_produce_choice

open Lantern.Proofs.ProduceChoice
open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceChoice Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 30000

abbrev stepBound (_ : Memory) (_ : Args) := 52

abbrev imageBytes := lantern_produce_choice.bytes0
private abbrev bodyLen := 176

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev divisor : Instr := ⟨.mov .d (.reg .rcx) (.imm 100),5⟩
private abbrev clear : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
private abbrev divStep : Instr := ⟨.muldiv .div .q (.reg .rcx),3⟩
private abbrev mulStep : Instr := ⟨.muldiv .mul .q (.reg .rcx),3⟩
private abbrev copy (d x : GPR) : Instr := ⟨.mov .q (.reg d) (.reg x),3⟩
private abbrev plus (d : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg .rax),3⟩
private abbrev adc (d : GPR) : Instr := ⟨.bin .adc .q (.reg d) (.imm 0#64),4⟩
private abbrev ones : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)),7⟩
private abbrev minus (x : GPR) : Instr := ⟨.bin .sub .q (.reg .rax) (.reg x),3⟩
private abbrev sbb (x : GPR) : Instr := ⟨.bin .sbb .q (.reg .rax) (.reg x),3⟩
private abbrev blank : Instr := ⟨.mov .d (.reg .rax) (.imm 0),5⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private abbrev testId : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, divisor, [0xb9,0x64,0x00,0x00,0x00]),
   (5, clear, [0x31,0xd2]),
   (7, readWord .rax .rdi 24 4, [0x48,0x8b,0x47,0x18]),
   (11, divStep, [0x48,0xf7,0xf1]),
   (14, copy .r11 .rax, [0x49,0x89,0xc3]),
   (17, readWord .rax .rdi 16 4, [0x48,0x8b,0x47,0x10]),
   (21, divStep, [0x48,0xf7,0xf1]),
   (24, copy .r10 .rax, [0x49,0x89,0xc2]),
   (27, readWord .rax .rdi 8 4, [0x48,0x8b,0x47,0x08]),
   (31, divStep, [0x48,0xf7,0xf1]),
   (34, copy .r9 .rax, [0x49,0x89,0xc1]),
   (37, readWord .rax .rdi 0 3, [0x48,0x8b,0x07]),
   (40, divStep, [0x48,0xf7,0xf1]),
   (43, copy .r8 .rax, [0x49,0x89,0xc0]),
   (46, readWord .rcx .rdi 64 4, [0x48,0x8b,0x4f,0x40]),
   (50, copy .rax .r8, [0x4c,0x89,0xc0]),
   (53, mulStep, [0x48,0xf7,0xe1]),
   (56, copy .r8 .rax, [0x49,0x89,0xc0]),
   (59, copy .rax .r9, [0x4c,0x89,0xc8]),
   (62, copy .r9 .rdx, [0x49,0x89,0xd1]),
   (65, mulStep, [0x48,0xf7,0xe1]),
   (68, plus .r9, [0x49,0x01,0xc1]),
   (71, adc .rdx, [0x48,0x83,0xd2,0x00]),
   (75, copy .rax .r10, [0x4c,0x89,0xd0]),
   (78, copy .r10 .rdx, [0x49,0x89,0xd2]),
   (81, mulStep, [0x48,0xf7,0xe1]),
   (84, plus .r10, [0x49,0x01,0xc2]),
   (87, adc .rdx, [0x48,0x83,0xd2,0x00]),
   (91, copy .rax .r11, [0x4c,0x89,0xd8]),
   (94, copy .r11 .rdx, [0x49,0x89,0xd3]),
   (97, mulStep, [0x48,0xf7,0xe1]),
   (100, plus .r11, [0x49,0x01,0xc3]),
   (103, adc .rdx, [0x48,0x83,0xd2,0x00]),
   (107, ones, [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff]),
   (114, testId, [0x48,0x85,0xd2]),
   (117, choose .ne .r8 .rax, [0x4c,0x0f,0x45,0xc0]),
   (121, choose .ne .r9 .rax, [0x4c,0x0f,0x45,0xc8]),
   (125, choose .ne .r10 .rax, [0x4c,0x0f,0x45,0xd0]),
   (129, choose .ne .r11 .rax, [0x4c,0x0f,0x45,0xd8]),
   (133, readWord .rax .rdi 32 4, [0x48,0x8b,0x47,0x20]),
   (137, minus .r8, [0x4c,0x29,0xc0]),
   (140, readWord .rax .rdi 40 4, [0x48,0x8b,0x47,0x28]),
   (144, sbb .r9, [0x4c,0x19,0xc8]),
   (147, readWord .rax .rdi 48 4, [0x48,0x8b,0x47,0x30]),
   (151, sbb .r10, [0x4c,0x19,0xd0]),
   (154, readWord .rax .rdi 56 4, [0x48,0x8b,0x47,0x38]),
   (158, sbb .r11, [0x4c,0x19,0xd8]),
   (161, blank, [0xb8,0x00,0x00,0x00,0x00]),
   (166, adc .rax, [0x48,0x83,0xd0,0x00]),
   (170, writeWord .rax .rsi 0 3, [0x48,0x89,0x06]),
   (173, zeroStatus, [0x31,0xc0]),
   (175, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by
  decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = bodyLen := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes)) ((instrAt)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes)) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) ((spec).readable m a) ((spec).writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic



structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdx ∧ g ≠ .r10 ∧ g ≠ .r11) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdx ∧ g ≠ .r10 ∧ g ≠ .r11) → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded ((imageBytes)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt)) off = some i)
    (fits : off + i.len ≤ ((imageBytes)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes)) ((instrAt)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; simp [bodyLen] at fits <;> omega)

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine).returned e f ∧ ((spec).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes) e.base mem := by
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by decide : (imageBytes).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes) e.base s.mem)
    {op : Instr} (found : (instrAt) i = some op)
    (fits : i + op.len ≤ (bodyLen)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,frame,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.sp
    · exact sp _ hx


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : (instrAt) i = some returnInstr) (bound : i+1 ≤ (bodyLen))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : result m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdx ∧ g ≠ .r10 ∧ g ≠ .r11) := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private theorem readStep {s : Cpu} (h : s.ms = none) (rd base : GPR) (d len : Nat) :
    step (readWord rd base d len) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get base + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl



private theorem writeStep {s : Cpu} (h : s.ms = none) (r base : GPR) (d len : Nat) :
    step (writeWord r base d len) s =
      (s.writeMem .q (s.regs.get base + addr d) (s.regs.get r)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

private theorem clearStep (s : Cpu) (h : Live s) : step clear s =
    next {put s .rdx 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2 := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

private def tested (s : Cpu) (r : GPR) : Cpu :=
  next {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem doTest (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.bin .test .q (.reg r) (.reg r),3⟩ s = tested s r := by
  rw [step_test_reg_reg _ _ _ h]
  simp [tested, getReg_q, trunc_q, BitVec.and_self]

private theorem testFlag (s : Cpu) (r : GPR) :
    Cc.e.eval (tested s r).flags = decide (s.regs.get r = 0) := by
  simp only [tested, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : s.regs.get r = 0
  · simp [h]
  · exact (beq_false_of_ne (show s.regs.get r ≠ 0#64 from h)).trans
      (decide_eq_false (show s.regs.get r ≠ 0#64 from h)).symm


private theorem step_mul_reg (src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get src
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    s'.regs.get .rdx = (Value.mulPair .q lo a).2 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.reg src), len⟩ s =
      let a := s.regs.get src
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_,rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]


private theorem pair (x y : Val) : Value.mulPair .q x y = (x*y, mulHi x y) := by
  unfold Value.mulPair
  rw [uval_q,uval_q]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 ((x.toNat * y.toNat) % 2^64)).toNat = _
    rw [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
  · rfl

private theorem quotientFits (s : Cpu) (x r : Val)
    (hx : s.regs.get .rax = x) (hr : s.regs.get .rdx = r)
    (hc : s.regs.get .rcx = 100) (bound : r.toNat < 100) :
    Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
    (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) = some (quotient x r,remainder x r) := by
  simp only [Cpu.mdHi,Cpu.readOperand,getReg_q,hx,hr,hc,Value.divPairU,Value.dividendU,uval_q]
  have hlt : ¬ (divN x r / 100 ≥ 2^64) := by unfold divN radix;omega
  simp only [show (100 : Val).toNat = 100 from rfl,show Size.q.bits = 64 from rfl,show (100 == (0 : Nat)) = false from rfl,
    Bool.false_eq_true,ite_false]
  unfold divN radix at hlt
  rw [ite_eq_right hlt]
  rfl

private theorem divide (s : Cpu) (hlive : s.ms = none) (qv rv : Val)
    (hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) = some (qv,rv)) :
    let s' := X86.step divStep s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = qv ∧ s'.regs.get .rdx = rv ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step divStep s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · simp [Cpu.setRip_regs,Cpu.setMdPair,setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem divisorExec (s : Cpu) (h : Live s)  :
    step divisor s = next (put s .rcx 100) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem onesExec (s : Cpu) (h : Live s)  :
    step ones s = next (put s .rax (-1)) 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem blankExec (s : Cpu) (h : Live s)  :
    step blank s = next (put s .rax 0) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem copyExec (s : Cpu) (h : Live s) (d x : GPR) :
    step (copy d x) s = next (put s d (s.regs.get x)) 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem plusExec (s : Cpu) (h : Live s) (d : GPR) :
    step (plus d) s = next {put s d (s.regs.get d + s.regs.get .rax) with
      flags := Flags.add .q (s.regs.get d) (s.regs.get .rax) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,Flags.addResult] <;> rfl

private theorem adcExec (s : Cpu) (h : Live s) (d : GPR) :
    step (adc d) s = next {put s d (s.regs.get d + addr s.flags.cf.toNat) with
      flags := Flags.adc .q (s.regs.get d) 0 s.flags.cf s.flags} 4 := by
  rw [step_adc_reg_op .q d false (.imm 0#64) (len := 4) h rfl]
  cases hc : s.flags.cf <;> simp [Cpu.readOperand,getReg_q,Value.writeView,trunc_q,
    Flags.adcResult,Flags.carryVal,hc] <;> rfl

private theorem plusFlag (x y : Val) (f : Flags) :
    (Flags.add .q x y f).cf = decide (radix ≤ y.toNat + x.toNat) := by
  simp only [Flags.add,Flags.addCF,uval_q,Nat.add_comm x.toNat y.toNat]
  rfl

private theorem minusExec (s : Cpu) (h : Live s) (x : GPR) :
    step (minus x) s = next {put s .rax (s.regs.get .rax - s.regs.get x) with
      flags := Flags.sub .q (s.regs.get .rax) (s.regs.get x) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,Flags.subResult] <;> rfl

private theorem sbbExec (s : Cpu) (h : Live s) (x : GPR) :
    step (sbb x) s = next {put s .rax (Flags.sbbResult .q (s.regs.get .rax) (s.regs.get x) s.flags.cf) with
      flags := Flags.sbb .q (s.regs.get .rax) (s.regs.get x) s.flags.cf s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem minusFlag (x y : Val) (f : Flags) :
    (Flags.sub .q x y f).cf = borrow x y false := by
  simp only [Flags.sub,Flags.subCF,uval_q,borrow,show false.toNat = 0 from rfl,Nat.add_zero]

private theorem sbbFlag (x y : Val) (b : Bool) (f : Flags) :
    (Flags.sbb .q x y b f).cf = borrow x y b := by
  simp only [Flags.sbb,Flags.sbbCF,uval_q,borrow]
  cases b <;> rfl

private theorem chooseStep (s : Cpu) (h : Live s) (cc : Cc) (d x : GPR) :
    step (choose cc d x) s = next (put s d
       (if cc.eval s.flags then s.regs.get x else s.regs.get d)) 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,choose,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q,Cpu.setReg,Value.writeView,trunc_q]
  <;> rfl

variable {e : Env} {m : Memory} {a : Args}

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+24),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+0),8⟩,
   ⟨false,addr (a.view+64),8⟩,
   ⟨false,addr (a.view+32),8⟩,
   ⟨false,addr (a.view+40),8⟩,
   ⟨false,addr (a.view+48),8⟩,
   ⟨false,addr (a.view+56),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

private abbrev bidRest0 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 0) (remainder (word m a 8) (remainder (word m a 16) (remainder (word m a 24) 0))))
private abbrev bidRest1 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 8) (remainder (word m a 16) (remainder (word m a 24) 0)))
private abbrev bidRest2 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 16) (remainder (word m a 24) 0))
private abbrev bidRest3 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 24) 0)
private abbrev bidDigit0 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 0) (bidRest1 m a))
private abbrev bidDigit1 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 8) (bidRest2 m a))
private abbrev bidDigit2 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 16) (bidRest3 m a))
private abbrev bidDigit3 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 24) 0)
private abbrev bidCarry0 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit0 m a) (word m a 64) 0)
private abbrev bidCarry1 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit1 m a) (word m a 64) (bidCarry0 m a))
private abbrev bidCarry2 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit2 m a) (word m a 64) (bidCarry1 m a))
private abbrev bidCarry3 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit3 m a) (word m a 64) (bidCarry2 m a))
private abbrev bidLimb0 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit0 m a) (word m a 64) 0)
private abbrev bidLimb1 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit1 m a) (word m a 64) (bidCarry0 m a))
private abbrev bidLimb2 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit2 m a) (word m a 64) (bidCarry1 m a))
private abbrev bidLimb3 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit3 m a) (word m a 64) (bidCarry2 m a))
private abbrev bidThreshold0 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb0 m a))
private abbrev bidThreshold1 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb1 m a))
private abbrev bidThreshold2 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb2 m a))
private abbrev bidThreshold3 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb3 m a))
private abbrev bidBorrow0 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 32) (bidThreshold0 m a) false)
private abbrev bidBorrow1 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 40) (bidThreshold1 m a) (bidBorrow0 m a))
private abbrev bidBorrow2 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 48) (bidThreshold2 m a) (bidBorrow1 m a))
private abbrev bidBorrow3 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 56) (bidThreshold3 m a) (bidBorrow2 m a))

private theorem part39 (ha : admitted e m a) (he : Entry m a)
    {s39 : Cpu} (H39 : At e s39 133 e.cpu.mem)
    (V39_r10 : s39.regs.get .r10 = (bidThreshold2 m a))
    (V39_r11 : s39.regs.get .r11 = (bidThreshold3 m a))
    (V39_r8 : s39.regs.get .r8 = (bidThreshold0 m a))
    (V39_r9 : s39.regs.get .r9 = (bidThreshold1 m a))
    : Runs e m a s39 ((trace e).drop 39) ((accesses e a).drop 5) := by
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s40,S39⟩ : ∃ b, b = step (readWord .rax .rdi 32 4) s39 := ⟨_,rfl⟩
  have H40 : At e s40 137 e.cpu.mem := by
    rw [S39,readStep H39.live]
    refine H39.same (len := 4) H39.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr39 : s39.regs.get .rdi + addr 32 = addr (a.view+32) := by
    rw [H39.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V40_rax : s40.regs.get .rax = (word m a 32) := by
    rw [S39,readStep H39.live,Cpu.setRip_regs,setReg_q_same,ptr39,H39.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 4 < 9))
  have obs39 : accessOf (readWord .rax .rdi 32 4) s39 = [⟨false,addr (a.view+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr39
  have V40_r10 : s40.regs.get .r10 = (bidThreshold2 m a) := by rw [S39,readStep H39.live];exact V39_r10
  have V40_r11 : s40.regs.get .r11 = (bidThreshold3 m a) := by rw [S39,readStep H39.live];exact V39_r11
  have V40_r8 : s40.regs.get .r8 = (bidThreshold0 m a) := by rw [S39,readStep H39.live];exact V39_r8
  have V40_r9 : s40.regs.get .r9 = (bidThreshold1 m a) := by rw [S39,readStep H39.live];exact V39_r9
  refine prepend ha H39 (H39.memory.symm ▸ bytes) (op := readWord .rax .rdi 32 4) rfl (by decide) S39
    rfl rfl rfl (items := [⟨false,addr (a.view+32),8⟩]) obs39 ?_
  obtain ⟨s41,S40⟩ : ∃ b, b = step (minus .r8) s40 := ⟨_,rfl⟩
  have H41 : At e s41 140 e.cpu.mem := by
    rw [S40,minusExec _ H40.live]
    refine H40.same (len := 3) H40.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have C41 : s41.flags.cf = bidBorrow0 m a := by
    rw [S40,minusExec _ H40.live]
    change (Flags.sub .q (s40.regs.get .rax) (s40.regs.get .r8) s40.flags).cf = _
    rw [minusFlag,V40_rax,V40_r8] <;> rfl
  have V41_r10 : s41.regs.get .r10 = (bidThreshold2 m a) := by rw [S40,minusExec _ H40.live];exact V40_r10
  have V41_r11 : s41.regs.get .r11 = (bidThreshold3 m a) := by rw [S40,minusExec _ H40.live];exact V40_r11
  have V41_r9 : s41.regs.get .r9 = (bidThreshold1 m a) := by rw [S40,minusExec _ H40.live];exact V40_r9
  refine prepend ha H40 (H40.memory.symm ▸ bytes) (op := minus .r8) rfl (by decide) S40
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s42,S41⟩ : ∃ b, b = step (readWord .rax .rdi 40 4) s41 := ⟨_,rfl⟩
  have H42 : At e s42 144 e.cpu.mem := by
    rw [S41,readStep H41.live]
    refine H41.same (len := 4) H41.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr41 : s41.regs.get .rdi + addr 40 = addr (a.view+40) := by
    rw [H41.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V42_rax : s42.regs.get .rax = (word m a 40) := by
    rw [S41,readStep H41.live,Cpu.setRip_regs,setReg_q_same,ptr41,H41.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 5 < 9))
  have obs41 : accessOf (readWord .rax .rdi 40 4) s41 = [⟨false,addr (a.view+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr41
  have C42 : s42.flags.cf = bidBorrow0 m a := by rw [S41,readStep H41.live];exact C41
  have V42_r10 : s42.regs.get .r10 = (bidThreshold2 m a) := by rw [S41,readStep H41.live];exact V41_r10
  have V42_r11 : s42.regs.get .r11 = (bidThreshold3 m a) := by rw [S41,readStep H41.live];exact V41_r11
  have V42_r9 : s42.regs.get .r9 = (bidThreshold1 m a) := by rw [S41,readStep H41.live];exact V41_r9
  refine prepend ha H41 (H41.memory.symm ▸ bytes) (op := readWord .rax .rdi 40 4) rfl (by decide) S41
    rfl rfl rfl (items := [⟨false,addr (a.view+40),8⟩]) obs41 ?_
  obtain ⟨s43,S42⟩ : ∃ b, b = step (sbb .r9) s42 := ⟨_,rfl⟩
  have H43 : At e s43 147 e.cpu.mem := by
    rw [S42,sbbExec _ H42.live]
    refine H42.same (len := 3) H42.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have C43 : s43.flags.cf = bidBorrow1 m a := by
    rw [S42,sbbExec _ H42.live]
    change (Flags.sbb .q (s42.regs.get .rax) (s42.regs.get .r9) s42.flags.cf s42.flags).cf = _
    rw [sbbFlag,V42_rax,V42_r9,C42] <;> rfl
  have V43_r10 : s43.regs.get .r10 = (bidThreshold2 m a) := by rw [S42,sbbExec _ H42.live];exact V42_r10
  have V43_r11 : s43.regs.get .r11 = (bidThreshold3 m a) := by rw [S42,sbbExec _ H42.live];exact V42_r11
  refine prepend ha H42 (H42.memory.symm ▸ bytes) (op := sbb .r9) rfl (by decide) S42
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s44,S43⟩ : ∃ b, b = step (readWord .rax .rdi 48 4) s43 := ⟨_,rfl⟩
  have H44 : At e s44 151 e.cpu.mem := by
    rw [S43,readStep H43.live]
    refine H43.same (len := 4) H43.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr43 : s43.regs.get .rdi + addr 48 = addr (a.view+48) := by
    rw [H43.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V44_rax : s44.regs.get .rax = (word m a 48) := by
    rw [S43,readStep H43.live,Cpu.setRip_regs,setReg_q_same,ptr43,H43.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 6 < 9))
  have obs43 : accessOf (readWord .rax .rdi 48 4) s43 = [⟨false,addr (a.view+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr43
  have C44 : s44.flags.cf = bidBorrow1 m a := by rw [S43,readStep H43.live];exact C43
  have V44_r10 : s44.regs.get .r10 = (bidThreshold2 m a) := by rw [S43,readStep H43.live];exact V43_r10
  have V44_r11 : s44.regs.get .r11 = (bidThreshold3 m a) := by rw [S43,readStep H43.live];exact V43_r11
  refine prepend ha H43 (H43.memory.symm ▸ bytes) (op := readWord .rax .rdi 48 4) rfl (by decide) S43
    rfl rfl rfl (items := [⟨false,addr (a.view+48),8⟩]) obs43 ?_
  obtain ⟨s45,S44⟩ : ∃ b, b = step (sbb .r10) s44 := ⟨_,rfl⟩
  have H45 : At e s45 154 e.cpu.mem := by
    rw [S44,sbbExec _ H44.live]
    refine H44.same (len := 3) H44.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have C45 : s45.flags.cf = bidBorrow2 m a := by
    rw [S44,sbbExec _ H44.live]
    change (Flags.sbb .q (s44.regs.get .rax) (s44.regs.get .r10) s44.flags.cf s44.flags).cf = _
    rw [sbbFlag,V44_rax,V44_r10,C44] <;> rfl
  have V45_r11 : s45.regs.get .r11 = (bidThreshold3 m a) := by rw [S44,sbbExec _ H44.live];exact V44_r11
  refine prepend ha H44 (H44.memory.symm ▸ bytes) (op := sbb .r10) rfl (by decide) S44
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s46,S45⟩ : ∃ b, b = step (readWord .rax .rdi 56 4) s45 := ⟨_,rfl⟩
  have H46 : At e s46 158 e.cpu.mem := by
    rw [S45,readStep H45.live]
    refine H45.same (len := 4) H45.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr45 : s45.regs.get .rdi + addr 56 = addr (a.view+56) := by
    rw [H45.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V46_rax : s46.regs.get .rax = (word m a 56) := by
    rw [S45,readStep H45.live,Cpu.setRip_regs,setReg_q_same,ptr45,H45.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 7 < 9))
  have obs45 : accessOf (readWord .rax .rdi 56 4) s45 = [⟨false,addr (a.view+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr45
  have C46 : s46.flags.cf = bidBorrow2 m a := by rw [S45,readStep H45.live];exact C45
  have V46_r11 : s46.regs.get .r11 = (bidThreshold3 m a) := by rw [S45,readStep H45.live];exact V45_r11
  refine prepend ha H45 (H45.memory.symm ▸ bytes) (op := readWord .rax .rdi 56 4) rfl (by decide) S45
    rfl rfl rfl (items := [⟨false,addr (a.view+56),8⟩]) obs45 ?_
  obtain ⟨s47,S46⟩ : ∃ b, b = step (sbb .r11) s46 := ⟨_,rfl⟩
  have H47 : At e s47 161 e.cpu.mem := by
    rw [S46,sbbExec _ H46.live]
    refine H46.same (len := 3) H46.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have C47 : s47.flags.cf = bidBorrow3 m a := by
    rw [S46,sbbExec _ H46.live]
    change (Flags.sbb .q (s46.regs.get .rax) (s46.regs.get .r11) s46.flags.cf s46.flags).cf = _
    rw [sbbFlag,V46_rax,V46_r11,C46] <;> rfl
  refine prepend ha H46 (H46.memory.symm ▸ bytes) (op := sbb .r11) rfl (by decide) S46
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s48,S47⟩ : ∃ b, b = step (blank) s47 := ⟨_,rfl⟩
  have H48 : At e s48 166 e.cpu.mem := by
    rw [S47,blankExec _ H47.live]
    refine H47.same (len := 5) H47.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V48_rax : s48.regs.get .rax = 0 := by
    rw [S47,blankExec _ H47.live]
    rfl
  have C48 : s48.flags.cf = bidBorrow3 m a := by rw [S47,blankExec _ H47.live];exact C47
  refine prepend ha H47 (H47.memory.symm ▸ bytes) (op := blank) rfl (by decide) S47
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s49,S48⟩ : ∃ b, b = step (adc .rax) s48 := ⟨_,rfl⟩
  have H49 : At e s49 170 e.cpu.mem := by
    rw [S48,adcExec _ H48.live]
    refine H48.same (len := 4) H48.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V49_rax : s49.regs.get .rax = (flag (bidBorrow3 m a)) := by
    rw [S48,adcExec _ H48.live]
    change s48.regs.get .rax + addr s48.flags.cf.toNat = _
    rw [V48_rax,C48,show (0 : Val) = 0#64 from rfl,BitVec.zero_add] <;> rfl
  refine prepend ha H48 (H48.memory.symm ▸ bytes) (op := adc .rax) rfl (by decide) S48
    rfl rfl rfl (items := []) rfl ?_
  have output : e.cpu.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  have gate : s49.regs.get .rax = addr (value m a 0) := V49_rax.trans (congrArg addr (choice_eq m a))
  have f49 : Filled m a 0 s49.mem.read := by
    rw [H49.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have ptr49 : s49.regs.get .rsi + addr 0 = addr (cell a 0) := by
    rw [H49.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  obtain ⟨s50,S49⟩ : ∃ t, t = step (writeWord .rax .rsi 0 3) s49 := ⟨_,rfl⟩
  have H50 : At e s50 173 s50.mem := by
    rw [S49,writeStep H49.live]
    refine ⟨H49.live,?_,rfl,H49.regs,H49.direction,H49.fp⟩
    change s49.rip + addr 3 = _
    rw [H49.pc,BitVec.add_assoc];rfl
  have f50 : Filled m a 1 s50.mem.read := by
    rw [S49,writeStep H49.live]
    change Filled _ _ _ (s49.mem.writeSize .q _ _).read
    rw [ptr49,gate]
    have hf := he.wordFit (by decide : 0 < 1)
    exact f49.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s49.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s49.mem _ _ hf)
  have obs49 : accessOf (writeWord .rax .rsi 0 3) s49 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H49.regs _ (by decide) (by decide) (by decide)).trans output
  refine prepend ha H49 (H49.memory.symm ▸ bytes) (op := writeWord .rax .rsi 0 3) rfl (by decide) S49
    rfl rfl rfl (items := [⟨true,addr a.out,8⟩]) obs49 ?_
  obtain ⟨s51,S50⟩ : ∃ b, b = step zeroStatus s50 := ⟨_,rfl⟩
  obtain ⟨H51,v51⟩ := zeroed H50 S50
  exact prepend ha H50 (loaded ha f50.frame) (op := zeroStatus) rfl (by decide) S50
    rfl rfl rfl (items := []) rfl (done ha 175 rfl (by decide) s51 H51 0 v51 ⟨f50.finish he,f50.frame⟩)

private theorem part33 (ha : admitted e m a) (he : Entry m a)
    {s33 : Cpu} (H33 : At e s33 107 e.cpu.mem)
    (V33_r10 : s33.regs.get .r10 = (bidLimb2 m a))
    (V33_r11 : s33.regs.get .r11 = (bidLimb3 m a))
    (V33_r8 : s33.regs.get .r8 = (bidLimb0 m a))
    (V33_r9 : s33.regs.get .r9 = (bidLimb1 m a))
    (V33_rdx : s33.regs.get .rdx = (bidCarry3 m a))
    : Runs e m a s33 ((trace e).drop 33) ((accesses e a).drop 5) := by
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  obtain ⟨s34,S33⟩ : ∃ b, b = step (ones) s33 := ⟨_,rfl⟩
  have H34 : At e s34 114 e.cpu.mem := by
    rw [S33,onesExec _ H33.live]
    refine H33.same (len := 7) H33.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V34_rax : s34.regs.get .rax = -1 := by
    rw [S33,onesExec _ H33.live]
    rfl
  have V34_r10 : s34.regs.get .r10 = (bidLimb2 m a) := by rw [S33,onesExec _ H33.live];exact V33_r10
  have V34_r11 : s34.regs.get .r11 = (bidLimb3 m a) := by rw [S33,onesExec _ H33.live];exact V33_r11
  have V34_r8 : s34.regs.get .r8 = (bidLimb0 m a) := by rw [S33,onesExec _ H33.live];exact V33_r8
  have V34_r9 : s34.regs.get .r9 = (bidLimb1 m a) := by rw [S33,onesExec _ H33.live];exact V33_r9
  have V34_rdx : s34.regs.get .rdx = (bidCarry3 m a) := by rw [S33,onesExec _ H33.live];exact V33_rdx
  refine prepend ha H33 (H33.memory.symm ▸ bytes) (op := ones) rfl (by decide) S33
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s35,S34⟩ : ∃ b, b = step (testId) s34 := ⟨_,rfl⟩
  have H35 : At e s35 117 e.cpu.mem := by
    rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live]
    refine H34.same (len := 3) H34.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have C35 : Cc.e.eval s35.flags = decide (bidCarry3 m a = 0) := by
    rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live,testFlag,V34_rdx]
  have V35_r10 : s35.regs.get .r10 = (bidLimb2 m a) := by rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live];exact V34_r10
  have V35_r11 : s35.regs.get .r11 = (bidLimb3 m a) := by rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live];exact V34_r11
  have V35_r8 : s35.regs.get .r8 = (bidLimb0 m a) := by rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live];exact V34_r8
  have V35_r9 : s35.regs.get .r9 = (bidLimb1 m a) := by rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live];exact V34_r9
  have V35_rax : s35.regs.get .rax = -1 := by rw [S34,show step testId s34 = _ from doTest s34 .rdx H34.live];exact V34_rax
  refine prepend ha H34 (H34.memory.symm ▸ bytes) (op := testId) rfl (by decide) S34
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s36,S35⟩ : ∃ b, b = step (choose .ne .r8 .rax) s35 := ⟨_,rfl⟩
  have H36 : At e s36 121 e.cpu.mem := by
    rw [S35,chooseStep _ H35.live]
    refine H35.same (len := 4) H35.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V36_r8 : s36.regs.get .r8 = (bidThreshold0 m a) := by
    rw [S35,chooseStep _ H35.live]
    change (if !Cc.e.eval s35.flags then s35.regs.get .rax else s35.regs.get .r8) = _
    rw [C35,V35_rax,V35_r8]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,fill,decide_eq_true_eq]
  have C36 : Cc.e.eval s36.flags = decide (bidCarry3 m a = 0) := by rw [S35,chooseStep _ H35.live];exact C35
  have V36_r10 : s36.regs.get .r10 = (bidLimb2 m a) := by rw [S35,chooseStep _ H35.live];exact V35_r10
  have V36_r11 : s36.regs.get .r11 = (bidLimb3 m a) := by rw [S35,chooseStep _ H35.live];exact V35_r11
  have V36_r9 : s36.regs.get .r9 = (bidLimb1 m a) := by rw [S35,chooseStep _ H35.live];exact V35_r9
  have V36_rax : s36.regs.get .rax = -1 := by rw [S35,chooseStep _ H35.live];exact V35_rax
  refine prepend ha H35 (H35.memory.symm ▸ bytes) (op := choose .ne .r8 .rax) rfl (by decide) S35
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s37,S36⟩ : ∃ b, b = step (choose .ne .r9 .rax) s36 := ⟨_,rfl⟩
  have H37 : At e s37 125 e.cpu.mem := by
    rw [S36,chooseStep _ H36.live]
    refine H36.same (len := 4) H36.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V37_r9 : s37.regs.get .r9 = (bidThreshold1 m a) := by
    rw [S36,chooseStep _ H36.live]
    change (if !Cc.e.eval s36.flags then s36.regs.get .rax else s36.regs.get .r9) = _
    rw [C36,V36_rax,V36_r9]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,fill,decide_eq_true_eq]
  have C37 : Cc.e.eval s37.flags = decide (bidCarry3 m a = 0) := by rw [S36,chooseStep _ H36.live];exact C36
  have V37_r10 : s37.regs.get .r10 = (bidLimb2 m a) := by rw [S36,chooseStep _ H36.live];exact V36_r10
  have V37_r11 : s37.regs.get .r11 = (bidLimb3 m a) := by rw [S36,chooseStep _ H36.live];exact V36_r11
  have V37_r8 : s37.regs.get .r8 = (bidThreshold0 m a) := by rw [S36,chooseStep _ H36.live];exact V36_r8
  have V37_rax : s37.regs.get .rax = -1 := by rw [S36,chooseStep _ H36.live];exact V36_rax
  refine prepend ha H36 (H36.memory.symm ▸ bytes) (op := choose .ne .r9 .rax) rfl (by decide) S36
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s38,S37⟩ : ∃ b, b = step (choose .ne .r10 .rax) s37 := ⟨_,rfl⟩
  have H38 : At e s38 129 e.cpu.mem := by
    rw [S37,chooseStep _ H37.live]
    refine H37.same (len := 4) H37.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.1 rfl).elim | rfl
  have V38_r10 : s38.regs.get .r10 = (bidThreshold2 m a) := by
    rw [S37,chooseStep _ H37.live]
    change (if !Cc.e.eval s37.flags then s37.regs.get .rax else s37.regs.get .r10) = _
    rw [C37,V37_rax,V37_r10]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,fill,decide_eq_true_eq]
  have C38 : Cc.e.eval s38.flags = decide (bidCarry3 m a = 0) := by rw [S37,chooseStep _ H37.live];exact C37
  have V38_r11 : s38.regs.get .r11 = (bidLimb3 m a) := by rw [S37,chooseStep _ H37.live];exact V37_r11
  have V38_r8 : s38.regs.get .r8 = (bidThreshold0 m a) := by rw [S37,chooseStep _ H37.live];exact V37_r8
  have V38_r9 : s38.regs.get .r9 = (bidThreshold1 m a) := by rw [S37,chooseStep _ H37.live];exact V37_r9
  have V38_rax : s38.regs.get .rax = -1 := by rw [S37,chooseStep _ H37.live];exact V37_rax
  refine prepend ha H37 (H37.memory.symm ▸ bytes) (op := choose .ne .r10 .rax) rfl (by decide) S37
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s39,S38⟩ : ∃ b, b = step (choose .ne .r11 .rax) s38 := ⟨_,rfl⟩
  have H39 : At e s39 133 e.cpu.mem := by
    rw [S38,chooseStep _ H38.live]
    refine H38.same (len := 4) H38.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.2 rfl).elim | rfl
  have V39_r11 : s39.regs.get .r11 = (bidThreshold3 m a) := by
    rw [S38,chooseStep _ H38.live]
    change (if !Cc.e.eval s38.flags then s38.regs.get .rax else s38.regs.get .r11) = _
    rw [C38,V38_rax,V38_r11]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,fill,decide_eq_true_eq]
  have V39_r10 : s39.regs.get .r10 = (bidThreshold2 m a) := by rw [S38,chooseStep _ H38.live];exact V38_r10
  have V39_r8 : s39.regs.get .r8 = (bidThreshold0 m a) := by rw [S38,chooseStep _ H38.live];exact V38_r8
  have V39_r9 : s39.regs.get .r9 = (bidThreshold1 m a) := by rw [S38,chooseStep _ H38.live];exact V38_r9
  refine prepend ha H38 (H38.memory.symm ▸ bytes) (op := choose .ne .r11 .rax) rfl (by decide) S38
    rfl rfl rfl (items := []) rfl ?_
  exact part39 ha he H39 V39_r10 V39_r11 V39_r8 V39_r9

private theorem part23 (ha : admitted e m a) (he : Entry m a)
    {s23 : Cpu} (H23 : At e s23 75 e.cpu.mem)
    (V23_r10 : s23.regs.get .r10 = (bidDigit2 m a))
    (V23_r11 : s23.regs.get .r11 = (bidDigit3 m a))
    (V23_r8 : s23.regs.get .r8 = (bidLimb0 m a))
    (V23_r9 : s23.regs.get .r9 = (bidLimb1 m a))
    (V23_rcx : s23.regs.get .rcx = (word m a 64))
    (V23_rdx : s23.regs.get .rdx = (bidCarry1 m a))
    : Runs e m a s23 ((trace e).drop 23) ((accesses e a).drop 5) := by
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  obtain ⟨s24,S23⟩ : ∃ b, b = step (copy .rax .r10) s23 := ⟨_,rfl⟩
  have H24 : At e s24 78 e.cpu.mem := by
    rw [S23,copyExec _ H23.live]
    refine H23.same (len := 3) H23.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V24_rax : s24.regs.get .rax = (bidDigit2 m a) := by
    rw [S23,copyExec _ H23.live]
    exact V23_r10
  have V24_r11 : s24.regs.get .r11 = (bidDigit3 m a) := by rw [S23,copyExec _ H23.live];exact V23_r11
  have V24_r8 : s24.regs.get .r8 = (bidLimb0 m a) := by rw [S23,copyExec _ H23.live];exact V23_r8
  have V24_r9 : s24.regs.get .r9 = (bidLimb1 m a) := by rw [S23,copyExec _ H23.live];exact V23_r9
  have V24_rcx : s24.regs.get .rcx = (word m a 64) := by rw [S23,copyExec _ H23.live];exact V23_rcx
  have V24_rdx : s24.regs.get .rdx = (bidCarry1 m a) := by rw [S23,copyExec _ H23.live];exact V23_rdx
  refine prepend ha H23 (H23.memory.symm ▸ bytes) (op := copy .rax .r10) rfl (by decide) S23
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s25,S24⟩ : ∃ b, b = step (copy .r10 .rdx) s24 := ⟨_,rfl⟩
  have H25 : At e s25 81 e.cpu.mem := by
    rw [S24,copyExec _ H24.live]
    refine H24.same (len := 3) H24.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.1 rfl).elim | rfl
  have V25_r10 : s25.regs.get .r10 = (bidCarry1 m a) := by
    rw [S24,copyExec _ H24.live]
    exact V24_rdx
  have V25_r11 : s25.regs.get .r11 = (bidDigit3 m a) := by rw [S24,copyExec _ H24.live];exact V24_r11
  have V25_r8 : s25.regs.get .r8 = (bidLimb0 m a) := by rw [S24,copyExec _ H24.live];exact V24_r8
  have V25_r9 : s25.regs.get .r9 = (bidLimb1 m a) := by rw [S24,copyExec _ H24.live];exact V24_r9
  have V25_rax : s25.regs.get .rax = (bidDigit2 m a) := by rw [S24,copyExec _ H24.live];exact V24_rax
  have V25_rcx : s25.regs.get .rcx = (word m a 64) := by rw [S24,copyExec _ H24.live];exact V24_rcx
  refine prepend ha H24 (H24.memory.symm ▸ bytes) (op := copy .r10 .rdx) rfl (by decide) S24
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s26,S25⟩ : ∃ b, b = step (mulStep) s25 := ⟨_,rfl⟩
  obtain ⟨live25,mem25,pc25,df25,fp25,lo25,hi25,kept25⟩ := step_mul_reg .rcx 3 _ H25.live
  have H26 : At e s26 84 e.cpu.mem := by
    rw [S25]
    exact H25.same (len := 3) live25 pc25 mem25 (fun g x _ z => kept25 g x z.2.2.1) df25 fp25
  have V26_rax : s26.regs.get .rax = (mulLo (bidDigit2 m a) (word m a 64)) := by
    rw [S25]
    refine (lo25).trans ?_
    rw [V25_rax,V25_rcx,pair]
    <;> rfl
  have V26_rdx : s26.regs.get .rdx = (mulHi (bidDigit2 m a) (word m a 64)) := by
    rw [S25]
    refine (hi25).trans ?_
    rw [V25_rax,V25_rcx,pair]
    <;> rfl
  have V26_r10 : s26.regs.get .r10 = (bidCarry1 m a) := by rw [S25];exact (kept25 .r10 (by decide) (by decide)).trans V25_r10
  have V26_r11 : s26.regs.get .r11 = (bidDigit3 m a) := by rw [S25];exact (kept25 .r11 (by decide) (by decide)).trans V25_r11
  have V26_r8 : s26.regs.get .r8 = (bidLimb0 m a) := by rw [S25];exact (kept25 .r8 (by decide) (by decide)).trans V25_r8
  have V26_r9 : s26.regs.get .r9 = (bidLimb1 m a) := by rw [S25];exact (kept25 .r9 (by decide) (by decide)).trans V25_r9
  have V26_rcx : s26.regs.get .rcx = (word m a 64) := by rw [S25];exact (kept25 .rcx (by decide) (by decide)).trans V25_rcx
  refine prepend ha H25 (H25.memory.symm ▸ bytes) (op := mulStep) rfl (by decide) S25
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s27,S26⟩ : ∃ b, b = step (plus .r10) s26 := ⟨_,rfl⟩
  have H27 : At e s27 87 e.cpu.mem := by
    rw [S26,plusExec _ H26.live]
    refine H26.same (len := 3) H26.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.1 rfl).elim | rfl
  have C27 : s27.flags.cf = decide (radix ≤ (mulLo (bidDigit2 m a) (word m a 64)).toNat + (bidCarry1 m a).toNat) := by
    rw [S26,plusExec _ H26.live]
    change (Flags.add .q (s26.regs.get .r10) (s26.regs.get .rax) s26.flags).cf = _
    rw [plusFlag,V26_r10,V26_rax]
  have V27_r10 : s27.regs.get .r10 = (bidLimb2 m a) := by
    rw [S26,plusExec _ H26.live]
    change s26.regs.get .r10 + s26.regs.get .rax = _
    rw [V26_r10,V26_rax,BitVec.add_comm]
    exact lowEq ..
  have V27_r11 : s27.regs.get .r11 = (bidDigit3 m a) := by rw [S26,plusExec _ H26.live];exact V26_r11
  have V27_r8 : s27.regs.get .r8 = (bidLimb0 m a) := by rw [S26,plusExec _ H26.live];exact V26_r8
  have V27_r9 : s27.regs.get .r9 = (bidLimb1 m a) := by rw [S26,plusExec _ H26.live];exact V26_r9
  have V27_rcx : s27.regs.get .rcx = (word m a 64) := by rw [S26,plusExec _ H26.live];exact V26_rcx
  have V27_rdx : s27.regs.get .rdx = (mulHi (bidDigit2 m a) (word m a 64)) := by rw [S26,plusExec _ H26.live];exact V26_rdx
  refine prepend ha H26 (H26.memory.symm ▸ bytes) (op := plus .r10) rfl (by decide) S26
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s28,S27⟩ : ∃ b, b = step (adc .rdx) s27 := ⟨_,rfl⟩
  have H28 : At e s28 91 e.cpu.mem := by
    rw [S27,adcExec _ H27.live]
    refine H27.same (len := 4) H27.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.1 rfl).elim | rfl
  have V28_rdx : s28.regs.get .rdx = (bidCarry2 m a) := by
    rw [S27,adcExec _ H27.live]
    change s27.regs.get .rdx + addr s27.flags.cf.toNat = _
    rw [V27_rdx,C27]
    exact highEq ..
  have V28_r10 : s28.regs.get .r10 = (bidLimb2 m a) := by rw [S27,adcExec _ H27.live];exact V27_r10
  have V28_r11 : s28.regs.get .r11 = (bidDigit3 m a) := by rw [S27,adcExec _ H27.live];exact V27_r11
  have V28_r8 : s28.regs.get .r8 = (bidLimb0 m a) := by rw [S27,adcExec _ H27.live];exact V27_r8
  have V28_r9 : s28.regs.get .r9 = (bidLimb1 m a) := by rw [S27,adcExec _ H27.live];exact V27_r9
  have V28_rcx : s28.regs.get .rcx = (word m a 64) := by rw [S27,adcExec _ H27.live];exact V27_rcx
  refine prepend ha H27 (H27.memory.symm ▸ bytes) (op := adc .rdx) rfl (by decide) S27
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s29,S28⟩ : ∃ b, b = step (copy .rax .r11) s28 := ⟨_,rfl⟩
  have H29 : At e s29 94 e.cpu.mem := by
    rw [S28,copyExec _ H28.live]
    refine H28.same (len := 3) H28.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V29_rax : s29.regs.get .rax = (bidDigit3 m a) := by
    rw [S28,copyExec _ H28.live]
    exact V28_r11
  have V29_r10 : s29.regs.get .r10 = (bidLimb2 m a) := by rw [S28,copyExec _ H28.live];exact V28_r10
  have V29_r8 : s29.regs.get .r8 = (bidLimb0 m a) := by rw [S28,copyExec _ H28.live];exact V28_r8
  have V29_r9 : s29.regs.get .r9 = (bidLimb1 m a) := by rw [S28,copyExec _ H28.live];exact V28_r9
  have V29_rcx : s29.regs.get .rcx = (word m a 64) := by rw [S28,copyExec _ H28.live];exact V28_rcx
  have V29_rdx : s29.regs.get .rdx = (bidCarry2 m a) := by rw [S28,copyExec _ H28.live];exact V28_rdx
  refine prepend ha H28 (H28.memory.symm ▸ bytes) (op := copy .rax .r11) rfl (by decide) S28
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s30,S29⟩ : ∃ b, b = step (copy .r11 .rdx) s29 := ⟨_,rfl⟩
  have H30 : At e s30 97 e.cpu.mem := by
    rw [S29,copyExec _ H29.live]
    refine H29.same (len := 3) H29.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.2 rfl).elim | rfl
  have V30_r11 : s30.regs.get .r11 = (bidCarry2 m a) := by
    rw [S29,copyExec _ H29.live]
    exact V29_rdx
  have V30_r10 : s30.regs.get .r10 = (bidLimb2 m a) := by rw [S29,copyExec _ H29.live];exact V29_r10
  have V30_r8 : s30.regs.get .r8 = (bidLimb0 m a) := by rw [S29,copyExec _ H29.live];exact V29_r8
  have V30_r9 : s30.regs.get .r9 = (bidLimb1 m a) := by rw [S29,copyExec _ H29.live];exact V29_r9
  have V30_rax : s30.regs.get .rax = (bidDigit3 m a) := by rw [S29,copyExec _ H29.live];exact V29_rax
  have V30_rcx : s30.regs.get .rcx = (word m a 64) := by rw [S29,copyExec _ H29.live];exact V29_rcx
  refine prepend ha H29 (H29.memory.symm ▸ bytes) (op := copy .r11 .rdx) rfl (by decide) S29
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s31,S30⟩ : ∃ b, b = step (mulStep) s30 := ⟨_,rfl⟩
  obtain ⟨live30,mem30,pc30,df30,fp30,lo30,hi30,kept30⟩ := step_mul_reg .rcx 3 _ H30.live
  have H31 : At e s31 100 e.cpu.mem := by
    rw [S30]
    exact H30.same (len := 3) live30 pc30 mem30 (fun g x _ z => kept30 g x z.2.2.1) df30 fp30
  have V31_rax : s31.regs.get .rax = (mulLo (bidDigit3 m a) (word m a 64)) := by
    rw [S30]
    refine (lo30).trans ?_
    rw [V30_rax,V30_rcx,pair]
    <;> rfl
  have V31_rdx : s31.regs.get .rdx = (mulHi (bidDigit3 m a) (word m a 64)) := by
    rw [S30]
    refine (hi30).trans ?_
    rw [V30_rax,V30_rcx,pair]
    <;> rfl
  have V31_r10 : s31.regs.get .r10 = (bidLimb2 m a) := by rw [S30];exact (kept30 .r10 (by decide) (by decide)).trans V30_r10
  have V31_r11 : s31.regs.get .r11 = (bidCarry2 m a) := by rw [S30];exact (kept30 .r11 (by decide) (by decide)).trans V30_r11
  have V31_r8 : s31.regs.get .r8 = (bidLimb0 m a) := by rw [S30];exact (kept30 .r8 (by decide) (by decide)).trans V30_r8
  have V31_r9 : s31.regs.get .r9 = (bidLimb1 m a) := by rw [S30];exact (kept30 .r9 (by decide) (by decide)).trans V30_r9
  refine prepend ha H30 (H30.memory.symm ▸ bytes) (op := mulStep) rfl (by decide) S30
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s32,S31⟩ : ∃ b, b = step (plus .r11) s31 := ⟨_,rfl⟩
  have H32 : At e s32 103 e.cpu.mem := by
    rw [S31,plusExec _ H31.live]
    refine H31.same (len := 3) H31.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.2 rfl).elim | rfl
  have C32 : s32.flags.cf = decide (radix ≤ (mulLo (bidDigit3 m a) (word m a 64)).toNat + (bidCarry2 m a).toNat) := by
    rw [S31,plusExec _ H31.live]
    change (Flags.add .q (s31.regs.get .r11) (s31.regs.get .rax) s31.flags).cf = _
    rw [plusFlag,V31_r11,V31_rax]
  have V32_r11 : s32.regs.get .r11 = (bidLimb3 m a) := by
    rw [S31,plusExec _ H31.live]
    change s31.regs.get .r11 + s31.regs.get .rax = _
    rw [V31_r11,V31_rax,BitVec.add_comm]
    exact lowEq ..
  have V32_r10 : s32.regs.get .r10 = (bidLimb2 m a) := by rw [S31,plusExec _ H31.live];exact V31_r10
  have V32_r8 : s32.regs.get .r8 = (bidLimb0 m a) := by rw [S31,plusExec _ H31.live];exact V31_r8
  have V32_r9 : s32.regs.get .r9 = (bidLimb1 m a) := by rw [S31,plusExec _ H31.live];exact V31_r9
  have V32_rdx : s32.regs.get .rdx = (mulHi (bidDigit3 m a) (word m a 64)) := by rw [S31,plusExec _ H31.live];exact V31_rdx
  refine prepend ha H31 (H31.memory.symm ▸ bytes) (op := plus .r11) rfl (by decide) S31
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s33,S32⟩ : ∃ b, b = step (adc .rdx) s32 := ⟨_,rfl⟩
  have H33 : At e s33 107 e.cpu.mem := by
    rw [S32,adcExec _ H32.live]
    refine H32.same (len := 4) H32.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.1 rfl).elim | rfl
  have V33_rdx : s33.regs.get .rdx = (bidCarry3 m a) := by
    rw [S32,adcExec _ H32.live]
    change s32.regs.get .rdx + addr s32.flags.cf.toNat = _
    rw [V32_rdx,C32]
    exact highEq ..
  have V33_r10 : s33.regs.get .r10 = (bidLimb2 m a) := by rw [S32,adcExec _ H32.live];exact V32_r10
  have V33_r11 : s33.regs.get .r11 = (bidLimb3 m a) := by rw [S32,adcExec _ H32.live];exact V32_r11
  have V33_r8 : s33.regs.get .r8 = (bidLimb0 m a) := by rw [S32,adcExec _ H32.live];exact V32_r8
  have V33_r9 : s33.regs.get .r9 = (bidLimb1 m a) := by rw [S32,adcExec _ H32.live];exact V32_r9
  refine prepend ha H32 (H32.memory.symm ▸ bytes) (op := adc .rdx) rfl (by decide) S32
    rfl rfl rfl (items := []) rfl ?_
  exact part33 ha he H33 V33_r10 V33_r11 V33_r8 V33_r9 V33_rdx

private theorem part14 (ha : admitted e m a) (he : Entry m a)
    {s14 : Cpu} (H14 : At e s14 46 e.cpu.mem)
    (V14_r10 : s14.regs.get .r10 = (bidDigit2 m a))
    (V14_r11 : s14.regs.get .r11 = (bidDigit3 m a))
    (V14_r8 : s14.regs.get .r8 = (bidDigit0 m a))
    (V14_r9 : s14.regs.get .r9 = (bidDigit1 m a))
    : Runs e m a s14 ((trace e).drop 14) ((accesses e a).drop 4) := by
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s15,S14⟩ : ∃ b, b = step (readWord .rcx .rdi 64 4) s14 := ⟨_,rfl⟩
  have H15 : At e s15 50 e.cpu.mem := by
    rw [S14,readStep H14.live]
    refine H14.same (len := 4) H14.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr14 : s14.regs.get .rdi + addr 64 = addr (a.view+64) := by
    rw [H14.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V15_rcx : s15.regs.get .rcx = (word m a 64) := by
    rw [S14,readStep H14.live,Cpu.setRip_regs,setReg_q_same,ptr14,H14.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 8 < 9))
  have obs14 : accessOf (readWord .rcx .rdi 64 4) s14 = [⟨false,addr (a.view+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr14
  have V15_r10 : s15.regs.get .r10 = (bidDigit2 m a) := by rw [S14,readStep H14.live];exact V14_r10
  have V15_r11 : s15.regs.get .r11 = (bidDigit3 m a) := by rw [S14,readStep H14.live];exact V14_r11
  have V15_r8 : s15.regs.get .r8 = (bidDigit0 m a) := by rw [S14,readStep H14.live];exact V14_r8
  have V15_r9 : s15.regs.get .r9 = (bidDigit1 m a) := by rw [S14,readStep H14.live];exact V14_r9
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := readWord .rcx .rdi 64 4) rfl (by decide) S14
    rfl rfl rfl (items := [⟨false,addr (a.view+64),8⟩]) obs14 ?_
  obtain ⟨s16,S15⟩ : ∃ b, b = step (copy .rax .r8) s15 := ⟨_,rfl⟩
  have H16 : At e s16 53 e.cpu.mem := by
    rw [S15,copyExec _ H15.live]
    refine H15.same (len := 3) H15.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V16_rax : s16.regs.get .rax = (bidDigit0 m a) := by
    rw [S15,copyExec _ H15.live]
    exact V15_r8
  have V16_r10 : s16.regs.get .r10 = (bidDigit2 m a) := by rw [S15,copyExec _ H15.live];exact V15_r10
  have V16_r11 : s16.regs.get .r11 = (bidDigit3 m a) := by rw [S15,copyExec _ H15.live];exact V15_r11
  have V16_r9 : s16.regs.get .r9 = (bidDigit1 m a) := by rw [S15,copyExec _ H15.live];exact V15_r9
  have V16_rcx : s16.regs.get .rcx = (word m a 64) := by rw [S15,copyExec _ H15.live];exact V15_rcx
  refine prepend ha H15 (H15.memory.symm ▸ bytes) (op := copy .rax .r8) rfl (by decide) S15
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s17,S16⟩ : ∃ b, b = step (mulStep) s16 := ⟨_,rfl⟩
  obtain ⟨live16,mem16,pc16,df16,fp16,lo16,hi16,kept16⟩ := step_mul_reg .rcx 3 _ H16.live
  have H17 : At e s17 56 e.cpu.mem := by
    rw [S16]
    exact H16.same (len := 3) live16 pc16 mem16 (fun g x _ z => kept16 g x z.2.2.1) df16 fp16
  have V17_rax : s17.regs.get .rax = (bidLimb0 m a) := by
    rw [S16]
    refine (lo16).trans ?_
    rw [V16_rax,V16_rcx,pair]
    exact low0 ..
  have V17_rdx : s17.regs.get .rdx = (bidCarry0 m a) := by
    rw [S16]
    refine (hi16).trans ?_
    rw [V16_rax,V16_rcx,pair]
    exact high0 ..
  have V17_r10 : s17.regs.get .r10 = (bidDigit2 m a) := by rw [S16];exact (kept16 .r10 (by decide) (by decide)).trans V16_r10
  have V17_r11 : s17.regs.get .r11 = (bidDigit3 m a) := by rw [S16];exact (kept16 .r11 (by decide) (by decide)).trans V16_r11
  have V17_r9 : s17.regs.get .r9 = (bidDigit1 m a) := by rw [S16];exact (kept16 .r9 (by decide) (by decide)).trans V16_r9
  have V17_rcx : s17.regs.get .rcx = (word m a 64) := by rw [S16];exact (kept16 .rcx (by decide) (by decide)).trans V16_rcx
  refine prepend ha H16 (H16.memory.symm ▸ bytes) (op := mulStep) rfl (by decide) S16
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s18,S17⟩ : ∃ b, b = step (copy .r8 .rax) s17 := ⟨_,rfl⟩
  have H18 : At e s18 59 e.cpu.mem := by
    rw [S17,copyExec _ H17.live]
    refine H17.same (len := 3) H17.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V18_r8 : s18.regs.get .r8 = (bidLimb0 m a) := by
    rw [S17,copyExec _ H17.live]
    exact V17_rax
  have V18_r10 : s18.regs.get .r10 = (bidDigit2 m a) := by rw [S17,copyExec _ H17.live];exact V17_r10
  have V18_r11 : s18.regs.get .r11 = (bidDigit3 m a) := by rw [S17,copyExec _ H17.live];exact V17_r11
  have V18_r9 : s18.regs.get .r9 = (bidDigit1 m a) := by rw [S17,copyExec _ H17.live];exact V17_r9
  have V18_rcx : s18.regs.get .rcx = (word m a 64) := by rw [S17,copyExec _ H17.live];exact V17_rcx
  have V18_rdx : s18.regs.get .rdx = (bidCarry0 m a) := by rw [S17,copyExec _ H17.live];exact V17_rdx
  refine prepend ha H17 (H17.memory.symm ▸ bytes) (op := copy .r8 .rax) rfl (by decide) S17
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s19,S18⟩ : ∃ b, b = step (copy .rax .r9) s18 := ⟨_,rfl⟩
  have H19 : At e s19 62 e.cpu.mem := by
    rw [S18,copyExec _ H18.live]
    refine H18.same (len := 3) H18.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V19_rax : s19.regs.get .rax = (bidDigit1 m a) := by
    rw [S18,copyExec _ H18.live]
    exact V18_r9
  have V19_r10 : s19.regs.get .r10 = (bidDigit2 m a) := by rw [S18,copyExec _ H18.live];exact V18_r10
  have V19_r11 : s19.regs.get .r11 = (bidDigit3 m a) := by rw [S18,copyExec _ H18.live];exact V18_r11
  have V19_r8 : s19.regs.get .r8 = (bidLimb0 m a) := by rw [S18,copyExec _ H18.live];exact V18_r8
  have V19_rcx : s19.regs.get .rcx = (word m a 64) := by rw [S18,copyExec _ H18.live];exact V18_rcx
  have V19_rdx : s19.regs.get .rdx = (bidCarry0 m a) := by rw [S18,copyExec _ H18.live];exact V18_rdx
  refine prepend ha H18 (H18.memory.symm ▸ bytes) (op := copy .rax .r9) rfl (by decide) S18
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s20,S19⟩ : ∃ b, b = step (copy .r9 .rdx) s19 := ⟨_,rfl⟩
  have H20 : At e s20 65 e.cpu.mem := by
    rw [S19,copyExec _ H19.live]
    refine H19.same (len := 3) H19.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V20_r9 : s20.regs.get .r9 = (bidCarry0 m a) := by
    rw [S19,copyExec _ H19.live]
    exact V19_rdx
  have V20_r10 : s20.regs.get .r10 = (bidDigit2 m a) := by rw [S19,copyExec _ H19.live];exact V19_r10
  have V20_r11 : s20.regs.get .r11 = (bidDigit3 m a) := by rw [S19,copyExec _ H19.live];exact V19_r11
  have V20_r8 : s20.regs.get .r8 = (bidLimb0 m a) := by rw [S19,copyExec _ H19.live];exact V19_r8
  have V20_rax : s20.regs.get .rax = (bidDigit1 m a) := by rw [S19,copyExec _ H19.live];exact V19_rax
  have V20_rcx : s20.regs.get .rcx = (word m a 64) := by rw [S19,copyExec _ H19.live];exact V19_rcx
  refine prepend ha H19 (H19.memory.symm ▸ bytes) (op := copy .r9 .rdx) rfl (by decide) S19
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s21,S20⟩ : ∃ b, b = step (mulStep) s20 := ⟨_,rfl⟩
  obtain ⟨live20,mem20,pc20,df20,fp20,lo20,hi20,kept20⟩ := step_mul_reg .rcx 3 _ H20.live
  have H21 : At e s21 68 e.cpu.mem := by
    rw [S20]
    exact H20.same (len := 3) live20 pc20 mem20 (fun g x _ z => kept20 g x z.2.2.1) df20 fp20
  have V21_rax : s21.regs.get .rax = (mulLo (bidDigit1 m a) (word m a 64)) := by
    rw [S20]
    refine (lo20).trans ?_
    rw [V20_rax,V20_rcx,pair]
    <;> rfl
  have V21_rdx : s21.regs.get .rdx = (mulHi (bidDigit1 m a) (word m a 64)) := by
    rw [S20]
    refine (hi20).trans ?_
    rw [V20_rax,V20_rcx,pair]
    <;> rfl
  have V21_r10 : s21.regs.get .r10 = (bidDigit2 m a) := by rw [S20];exact (kept20 .r10 (by decide) (by decide)).trans V20_r10
  have V21_r11 : s21.regs.get .r11 = (bidDigit3 m a) := by rw [S20];exact (kept20 .r11 (by decide) (by decide)).trans V20_r11
  have V21_r8 : s21.regs.get .r8 = (bidLimb0 m a) := by rw [S20];exact (kept20 .r8 (by decide) (by decide)).trans V20_r8
  have V21_r9 : s21.regs.get .r9 = (bidCarry0 m a) := by rw [S20];exact (kept20 .r9 (by decide) (by decide)).trans V20_r9
  have V21_rcx : s21.regs.get .rcx = (word m a 64) := by rw [S20];exact (kept20 .rcx (by decide) (by decide)).trans V20_rcx
  refine prepend ha H20 (H20.memory.symm ▸ bytes) (op := mulStep) rfl (by decide) S20
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s22,S21⟩ : ∃ b, b = step (plus .r9) s21 := ⟨_,rfl⟩
  have H22 : At e s22 71 e.cpu.mem := by
    rw [S21,plusExec _ H21.live]
    refine H21.same (len := 3) H21.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have C22 : s22.flags.cf = decide (radix ≤ (mulLo (bidDigit1 m a) (word m a 64)).toNat + (bidCarry0 m a).toNat) := by
    rw [S21,plusExec _ H21.live]
    change (Flags.add .q (s21.regs.get .r9) (s21.regs.get .rax) s21.flags).cf = _
    rw [plusFlag,V21_r9,V21_rax]
  have V22_r9 : s22.regs.get .r9 = (bidLimb1 m a) := by
    rw [S21,plusExec _ H21.live]
    change s21.regs.get .r9 + s21.regs.get .rax = _
    rw [V21_r9,V21_rax,BitVec.add_comm]
    exact lowEq ..
  have V22_r10 : s22.regs.get .r10 = (bidDigit2 m a) := by rw [S21,plusExec _ H21.live];exact V21_r10
  have V22_r11 : s22.regs.get .r11 = (bidDigit3 m a) := by rw [S21,plusExec _ H21.live];exact V21_r11
  have V22_r8 : s22.regs.get .r8 = (bidLimb0 m a) := by rw [S21,plusExec _ H21.live];exact V21_r8
  have V22_rcx : s22.regs.get .rcx = (word m a 64) := by rw [S21,plusExec _ H21.live];exact V21_rcx
  have V22_rdx : s22.regs.get .rdx = (mulHi (bidDigit1 m a) (word m a 64)) := by rw [S21,plusExec _ H21.live];exact V21_rdx
  refine prepend ha H21 (H21.memory.symm ▸ bytes) (op := plus .r9) rfl (by decide) S21
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s23,S22⟩ : ∃ b, b = step (adc .rdx) s22 := ⟨_,rfl⟩
  have H23 : At e s23 75 e.cpu.mem := by
    rw [S22,adcExec _ H22.live]
    refine H22.same (len := 4) H22.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.1 rfl).elim | rfl
  have V23_rdx : s23.regs.get .rdx = (bidCarry1 m a) := by
    rw [S22,adcExec _ H22.live]
    change s22.regs.get .rdx + addr s22.flags.cf.toNat = _
    rw [V22_rdx,C22]
    exact highEq ..
  have V23_r10 : s23.regs.get .r10 = (bidDigit2 m a) := by rw [S22,adcExec _ H22.live];exact V22_r10
  have V23_r11 : s23.regs.get .r11 = (bidDigit3 m a) := by rw [S22,adcExec _ H22.live];exact V22_r11
  have V23_r8 : s23.regs.get .r8 = (bidLimb0 m a) := by rw [S22,adcExec _ H22.live];exact V22_r8
  have V23_r9 : s23.regs.get .r9 = (bidLimb1 m a) := by rw [S22,adcExec _ H22.live];exact V22_r9
  have V23_rcx : s23.regs.get .rcx = (word m a 64) := by rw [S22,adcExec _ H22.live];exact V22_rcx
  refine prepend ha H22 (H22.memory.symm ▸ bytes) (op := adc .rdx) rfl (by decide) S22
    rfl rfl rfl (items := []) rfl ?_
  exact part23 ha he H23 V23_r10 V23_r11 V23_r8 V23_r9 V23_rcx V23_rdx

private theorem part0 (ha : admitted e m a) (he : Entry m a)
    {s0 : Cpu} (H0 : At e s0 0 e.cpu.mem)
    : Runs e m a s0 ((trace e).drop 0) ((accesses e a).drop 0) := by
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s1,S0⟩ : ∃ b, b = step (divisor) s0 := ⟨_,rfl⟩
  have H1 : At e s1 5 e.cpu.mem := by
    rw [S0,divisorExec _ H0.live]
    refine H0.same (len := 5) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V1_rcx : s1.regs.get .rcx = 100 := by
    rw [S0,divisorExec _ H0.live]
    rfl
  refine prepend ha H0 (H0.memory.symm ▸ bytes) (op := divisor) rfl (by decide) S0
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s2,S1⟩ : ∃ b, b = step (clear) s1 := ⟨_,rfl⟩
  have H2 : At e s2 7 e.cpu.mem := by
    rw [S1,clearStep _ H1.live]
    refine H1.same (len := 2) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.1 rfl).elim | rfl
  have V2_rdx : s2.regs.get .rdx = 0 := by
    rw [S1,clearStep _ H1.live]
    rfl
  have V2_rcx : s2.regs.get .rcx = 100 := by rw [S1,clearStep _ H1.live];exact V1_rcx
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := clear) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s3,S2⟩ : ∃ b, b = step (readWord .rax .rdi 24 4) s2 := ⟨_,rfl⟩
  have H3 : At e s3 11 e.cpu.mem := by
    rw [S2,readStep H2.live]
    refine H2.same (len := 4) H2.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr2 : s2.regs.get .rdi + addr 24 = addr (a.view+24) := by
    rw [H2.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V3_rax : s3.regs.get .rax = (word m a 24) := by
    rw [S2,readStep H2.live,Cpu.setRip_regs,setReg_q_same,ptr2,H2.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 3 < 9))
  have obs2 : accessOf (readWord .rax .rdi 24 4) s2 = [⟨false,addr (a.view+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr2
  have V3_rcx : s3.regs.get .rcx = 100 := by rw [S2,readStep H2.live];exact V2_rcx
  have V3_rdx : s3.regs.get .rdx = 0 := by rw [S2,readStep H2.live];exact V2_rdx
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := readWord .rax .rdi 24 4) rfl (by decide) S2
    rfl rfl rfl (items := [⟨false,addr (a.view+24),8⟩]) obs2 ?_
  obtain ⟨s4,S3⟩ : ∃ b, b = step (divStep) s3 := ⟨_,rfl⟩
  obtain ⟨live3,mem3,pc3,df3,fp3,lo3,hi3,kept3⟩ := divide _ H3.live _ _ (quotientFits s3 _ _ V3_rax V3_rdx V3_rcx (by decide))
  have H4 : At e s4 14 e.cpu.mem := by
    rw [S3]
    exact H3.same (len := 3) live3 pc3 mem3 (fun g x _ z => kept3 g x z.2.2.1) df3 fp3
  have V4_rax : s4.regs.get .rax = (bidDigit3 m a) := by
    rw [S3]
    exact lo3
  have V4_rdx : s4.regs.get .rdx = (bidRest3 m a) := by
    rw [S3]
    exact hi3
  have V4_rcx : s4.regs.get .rcx = 100 := by rw [S3];exact (kept3 .rcx (by decide) (by decide)).trans V3_rcx
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := divStep) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s5,S4⟩ : ∃ b, b = step (copy .r11 .rax) s4 := ⟨_,rfl⟩
  have H5 : At e s5 17 e.cpu.mem := by
    rw [S4,copyExec _ H4.live]
    refine H4.same (len := 3) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.2 rfl).elim | rfl
  have V5_r11 : s5.regs.get .r11 = (bidDigit3 m a) := by
    rw [S4,copyExec _ H4.live]
    exact V4_rax
  have V5_rcx : s5.regs.get .rcx = 100 := by rw [S4,copyExec _ H4.live];exact V4_rcx
  have V5_rdx : s5.regs.get .rdx = (bidRest3 m a) := by rw [S4,copyExec _ H4.live];exact V4_rdx
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := copy .r11 .rax) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s6,S5⟩ : ∃ b, b = step (readWord .rax .rdi 16 4) s5 := ⟨_,rfl⟩
  have H6 : At e s6 21 e.cpu.mem := by
    rw [S5,readStep H5.live]
    refine H5.same (len := 4) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr5 : s5.regs.get .rdi + addr 16 = addr (a.view+16) := by
    rw [H5.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V6_rax : s6.regs.get .rax = (word m a 16) := by
    rw [S5,readStep H5.live,Cpu.setRip_regs,setReg_q_same,ptr5,H5.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 2 < 9))
  have obs5 : accessOf (readWord .rax .rdi 16 4) s5 = [⟨false,addr (a.view+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr5
  have V6_r11 : s6.regs.get .r11 = (bidDigit3 m a) := by rw [S5,readStep H5.live];exact V5_r11
  have V6_rcx : s6.regs.get .rcx = 100 := by rw [S5,readStep H5.live];exact V5_rcx
  have V6_rdx : s6.regs.get .rdx = (bidRest3 m a) := by rw [S5,readStep H5.live];exact V5_rdx
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := readWord .rax .rdi 16 4) rfl (by decide) S5
    rfl rfl rfl (items := [⟨false,addr (a.view+16),8⟩]) obs5 ?_
  obtain ⟨s7,S6⟩ : ∃ b, b = step (divStep) s6 := ⟨_,rfl⟩
  obtain ⟨live6,mem6,pc6,df6,fp6,lo6,hi6,kept6⟩ := divide _ H6.live _ _ (quotientFits s6 _ _ V6_rax V6_rdx V6_rcx (remLt ..))
  have H7 : At e s7 24 e.cpu.mem := by
    rw [S6]
    exact H6.same (len := 3) live6 pc6 mem6 (fun g x _ z => kept6 g x z.2.2.1) df6 fp6
  have V7_rax : s7.regs.get .rax = (bidDigit2 m a) := by
    rw [S6]
    exact lo6
  have V7_rdx : s7.regs.get .rdx = (bidRest2 m a) := by
    rw [S6]
    exact hi6
  have V7_r11 : s7.regs.get .r11 = (bidDigit3 m a) := by rw [S6];exact (kept6 .r11 (by decide) (by decide)).trans V6_r11
  have V7_rcx : s7.regs.get .rcx = 100 := by rw [S6];exact (kept6 .rcx (by decide) (by decide)).trans V6_rcx
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := divStep) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s8,S7⟩ : ∃ b, b = step (copy .r10 .rax) s7 := ⟨_,rfl⟩
  have H8 : At e s8 27 e.cpu.mem := by
    rw [S7,copyExec _ H7.live]
    refine H7.same (len := 3) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2.2.1 rfl).elim | rfl
  have V8_r10 : s8.regs.get .r10 = (bidDigit2 m a) := by
    rw [S7,copyExec _ H7.live]
    exact V7_rax
  have V8_r11 : s8.regs.get .r11 = (bidDigit3 m a) := by rw [S7,copyExec _ H7.live];exact V7_r11
  have V8_rcx : s8.regs.get .rcx = 100 := by rw [S7,copyExec _ H7.live];exact V7_rcx
  have V8_rdx : s8.regs.get .rdx = (bidRest2 m a) := by rw [S7,copyExec _ H7.live];exact V7_rdx
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := copy .r10 .rax) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s9,S8⟩ : ∃ b, b = step (readWord .rax .rdi 8 4) s8 := ⟨_,rfl⟩
  have H9 : At e s9 31 e.cpu.mem := by
    rw [S8,readStep H8.live]
    refine H8.same (len := 4) H8.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr8 : s8.regs.get .rdi + addr 8 = addr (a.view+8) := by
    rw [H8.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V9_rax : s9.regs.get .rax = (word m a 8) := by
    rw [S8,readStep H8.live,Cpu.setRip_regs,setReg_q_same,ptr8,H8.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 1 < 9))
  have obs8 : accessOf (readWord .rax .rdi 8 4) s8 = [⟨false,addr (a.view+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr8
  have V9_r10 : s9.regs.get .r10 = (bidDigit2 m a) := by rw [S8,readStep H8.live];exact V8_r10
  have V9_r11 : s9.regs.get .r11 = (bidDigit3 m a) := by rw [S8,readStep H8.live];exact V8_r11
  have V9_rcx : s9.regs.get .rcx = 100 := by rw [S8,readStep H8.live];exact V8_rcx
  have V9_rdx : s9.regs.get .rdx = (bidRest2 m a) := by rw [S8,readStep H8.live];exact V8_rdx
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := readWord .rax .rdi 8 4) rfl (by decide) S8
    rfl rfl rfl (items := [⟨false,addr (a.view+8),8⟩]) obs8 ?_
  obtain ⟨s10,S9⟩ : ∃ b, b = step (divStep) s9 := ⟨_,rfl⟩
  obtain ⟨live9,mem9,pc9,df9,fp9,lo9,hi9,kept9⟩ := divide _ H9.live _ _ (quotientFits s9 _ _ V9_rax V9_rdx V9_rcx (remLt ..))
  have H10 : At e s10 34 e.cpu.mem := by
    rw [S9]
    exact H9.same (len := 3) live9 pc9 mem9 (fun g x _ z => kept9 g x z.2.2.1) df9 fp9
  have V10_rax : s10.regs.get .rax = (bidDigit1 m a) := by
    rw [S9]
    exact lo9
  have V10_rdx : s10.regs.get .rdx = (bidRest1 m a) := by
    rw [S9]
    exact hi9
  have V10_r10 : s10.regs.get .r10 = (bidDigit2 m a) := by rw [S9];exact (kept9 .r10 (by decide) (by decide)).trans V9_r10
  have V10_r11 : s10.regs.get .r11 = (bidDigit3 m a) := by rw [S9];exact (kept9 .r11 (by decide) (by decide)).trans V9_r11
  have V10_rcx : s10.regs.get .rcx = 100 := by rw [S9];exact (kept9 .rcx (by decide) (by decide)).trans V9_rcx
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := divStep) rfl (by decide) S9
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s11,S10⟩ : ∃ b, b = step (copy .r9 .rax) s10 := ⟨_,rfl⟩
  have H11 : At e s11 37 e.cpu.mem := by
    rw [S10,copyExec _ H10.live]
    refine H10.same (len := 3) H10.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V11_r9 : s11.regs.get .r9 = (bidDigit1 m a) := by
    rw [S10,copyExec _ H10.live]
    exact V10_rax
  have V11_r10 : s11.regs.get .r10 = (bidDigit2 m a) := by rw [S10,copyExec _ H10.live];exact V10_r10
  have V11_r11 : s11.regs.get .r11 = (bidDigit3 m a) := by rw [S10,copyExec _ H10.live];exact V10_r11
  have V11_rcx : s11.regs.get .rcx = 100 := by rw [S10,copyExec _ H10.live];exact V10_rcx
  have V11_rdx : s11.regs.get .rdx = (bidRest1 m a) := by rw [S10,copyExec _ H10.live];exact V10_rdx
  refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := copy .r9 .rax) rfl (by decide) S10
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s12,S11⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s11 := ⟨_,rfl⟩
  have H12 : At e s12 40 e.cpu.mem := by
    rw [S11,readStep H11.live]
    refine H11.same (len := 3) H11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr11 : s11.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H11.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V12_rax : s12.regs.get .rax = (word m a 0) := by
    rw [S11,readStep H11.live,Cpu.setRip_regs,setReg_q_same,ptr11,H11.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 0 < 9))
  have obs11 : accessOf (readWord .rax .rdi 0 3) s11 = [⟨false,addr (a.view+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H11.regs _ (by decide) (by decide) (by decide)).trans input
  have V12_r10 : s12.regs.get .r10 = (bidDigit2 m a) := by rw [S11,readStep H11.live];exact V11_r10
  have V12_r11 : s12.regs.get .r11 = (bidDigit3 m a) := by rw [S11,readStep H11.live];exact V11_r11
  have V12_r9 : s12.regs.get .r9 = (bidDigit1 m a) := by rw [S11,readStep H11.live];exact V11_r9
  have V12_rcx : s12.regs.get .rcx = 100 := by rw [S11,readStep H11.live];exact V11_rcx
  have V12_rdx : s12.regs.get .rdx = (bidRest1 m a) := by rw [S11,readStep H11.live];exact V11_rdx
  refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := readWord .rax .rdi 0 3) rfl (by decide) S11
    rfl rfl rfl (items := [⟨false,addr (a.view+0),8⟩]) obs11 ?_
  obtain ⟨s13,S12⟩ : ∃ b, b = step (divStep) s12 := ⟨_,rfl⟩
  obtain ⟨live12,mem12,pc12,df12,fp12,lo12,hi12,kept12⟩ := divide _ H12.live _ _ (quotientFits s12 _ _ V12_rax V12_rdx V12_rcx (remLt ..))
  have H13 : At e s13 43 e.cpu.mem := by
    rw [S12]
    exact H12.same (len := 3) live12 pc12 mem12 (fun g x _ z => kept12 g x z.2.2.1) df12 fp12
  have V13_rax : s13.regs.get .rax = (bidDigit0 m a) := by
    rw [S12]
    exact lo12
  have V13_r10 : s13.regs.get .r10 = (bidDigit2 m a) := by rw [S12];exact (kept12 .r10 (by decide) (by decide)).trans V12_r10
  have V13_r11 : s13.regs.get .r11 = (bidDigit3 m a) := by rw [S12];exact (kept12 .r11 (by decide) (by decide)).trans V12_r11
  have V13_r9 : s13.regs.get .r9 = (bidDigit1 m a) := by rw [S12];exact (kept12 .r9 (by decide) (by decide)).trans V12_r9
  refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := divStep) rfl (by decide) S12
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s14,S13⟩ : ∃ b, b = step (copy .r8 .rax) s13 := ⟨_,rfl⟩
  have H14 : At e s14 46 e.cpu.mem := by
    rw [S13,copyExec _ H13.live]
    refine H13.same (len := 3) H13.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V14_r8 : s14.regs.get .r8 = (bidDigit0 m a) := by
    rw [S13,copyExec _ H13.live]
    exact V13_rax
  have V14_r10 : s14.regs.get .r10 = (bidDigit2 m a) := by rw [S13,copyExec _ H13.live];exact V13_r10
  have V14_r11 : s14.regs.get .r11 = (bidDigit3 m a) := by rw [S13,copyExec _ H13.live];exact V13_r11
  have V14_r9 : s14.regs.get .r9 = (bidDigit1 m a) := by rw [S13,copyExec _ H13.live];exact V13_r9
  refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := copy .r8 .rax) rfl (by decide) S13
    rfl rfl rfl (items := []) rfl ?_
  exact part14 ha he H14 V14_r10 V14_r11 V14_r8 V14_r9

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  exact part0 ha he H0

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  unfold accesses at hraw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hraw


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact  (accessInside (off := 24) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 16) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 8) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 64) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 32) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 40) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 48) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 56) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 0) (len := 8) (w := true) (he.outFit) (by decide) hp)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hres.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, program, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl 52 }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩ <;> rfl

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.ProduceChoice.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬Within 0x20038 72 p; unfold Within; omega
      · change ¬(Within 0x30000 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_produce_choice
