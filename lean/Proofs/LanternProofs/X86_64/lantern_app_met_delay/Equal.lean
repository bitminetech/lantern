import LanternReference.AppMetDelay
import LanternModels.X86_64.lantern_app_met_delayImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_app_met_delay

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetDelay Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args)  := 20

abbrev imageBytes := lantern_app_met_delay.bytes0
private abbrev bodyLen := 70

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev multiply : Instr := ⟨.muldiv .mul .q (.reg .rcx),3⟩
private abbrev full : Instr := ⟨.mov .q (.reg .r9) (.imm (-1)),7⟩
private abbrev scale : Instr := ⟨.mov .d (.reg .rax) (.imm 1000),5⟩
private abbrev check : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
private abbrev diff (x : GPR) : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg x),3⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, readWord .rcx .rdi 8 4, [0x48, 0x8b, 0x4f, 0x08]),
   (7, multiply, [0x48, 0xf7, 0xe1]),
   (10, full, [0x49, 0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff]),
   (17, clear .r8, [0x45, 0x31, 0xc0]),
   (20, check, [0x48, 0x85, 0xd2]),
   (23, choose .ne .rax .r9, [0x49, 0x0f, 0x45, 0xc1]),
   (27, readWord .rcx .rdi 16 4, [0x48, 0x8b, 0x4f, 0x10]),
   (31, readWord .rdx .rdi 24 4, [0x48, 0x8b, 0x57, 0x18]),
   (35, diff .rdx, [0x48, 0x29, 0xd1]),
   (38, choose .b .rcx .r8, [0x49, 0x0f, 0x42, 0xc8]),
   (42, diff .rax, [0x48, 0x29, 0xc1]),
   (45, choose .b .rcx .r8, [0x49, 0x0f, 0x42, 0xc8]),
   (49, scale, [0xb8, 0xe8, 0x03, 0x00, 0x00]),
   (54, multiply, [0x48, 0xf7, 0xe1]),
   (57, check, [0x48, 0x85, 0xd2]),
   (60, choose .ne .rax .r9, [0x49, 0x0f, 0x45, 0xc1]),
   (64, writeWord .rax .rsi 0 3, [0x48, 0x89, 0x06]),
   (67, zeroStatus, [0x31, 0xc0]),
   (69, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdx) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdx) → t.regs.get g = s.regs.get g)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdx) := by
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

private def xorClear (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem clearStep (s : Cpu) (g : GPR) (h : Live s) : step (clear g) s = xorClear s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorClear, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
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


private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]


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


private theorem pair (x y : Val) : Value.mulPair .q x y = (x*y, high x y) := by
  unfold Value.mulPair
  rw [uval_q,uval_q]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 ((x.toNat * y.toNat) % 2^64)).toNat = _
    rw [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
  · rfl

private theorem cap (x y : Val) :
    (if high x y = 0 then x*y else -1) = product x y := rfl

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q]

private theorem diffStep (s : Cpu) (h : Live s) (x : GPR) :
    step (diff x) s = next {s with
      regs := s.regs.set .rcx (s.regs.get .rcx - s.regs.get x)
      flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get x) s.flags} 3 := by
  rw [step_sub_reg_reg _ _ _ h]
  simp [getReg_q,Flags.subResult,Value.writeView,trunc_q] <;> rfl

private theorem checkFlag (s : Cpu) :
    Cc.eval .ne (tested s .rdx).flags = decide (s.regs.get .rdx ≠ 0) := by
  have e := testFlag s .rdx
  change (!Cc.eval .e (tested s .rdx).flags) = _
  rw [e]
  by_cases z : s.regs.get .rdx = 0 <;> simp [z]

private theorem fullStep (s : Cpu) (h : Live s) :
    step full s = next (put s .r9 (-1)) 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem scaleStep (s : Cpu) (h : Live s) :
    step scale s = next (put s .rax 1000) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem chooseStep (s : Cpu) (h : Live s) (cc : Cc) (d x : GPR) :
    step (choose cc d x) s = next (put s d
       (if cc.eval s.flags then s.regs.get x else s.regs.get d)) 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,choose,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q,Cpu.setReg,Value.writeView,trunc_q]
  <;> rfl

variable {e : Env} {m : Memory} {a : Args}

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.view,8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+24),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])


  have outputPtr : e.cpu.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  let slot := word m a.view
  let duration := word m (a.view+8)
  let now := word m (a.view+16)
  let genesis := word m (a.view+24)
  let ms := product slot duration
  let elapsed := minus now genesis
  let delta := minus elapsed ms
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V1_rax : s1.regs.get .rax = slot := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.sub (off := 0) (by decide))
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr a.view,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H0.regs _ (by decide) (by decide) (by decide)).trans input
  obtain ⟨s2,S1⟩ : ∃ b, b = step (readWord .rcx .rdi 8 4) s1 := ⟨_,rfl⟩
  have H2 : At e s2 7 e.cpu.mem := by
    rw [S1,readStep H1.live]
    refine H1.same (len := 4) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr1 : s1.regs.get .rdi + addr 8 = addr (a.view+8) := by
    rw [H1.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V2_rcx : s2.regs.get .rcx = duration := by
    rw [S1,readStep H1.live,Cpu.setRip_regs,setReg_q_same,ptr1,H1.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.sub (off := 8) (by decide))
  have obs1 : accessOf (readWord .rcx .rdi 8 4) s1 = [⟨false,addr (a.view+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr1
  have V2_rax : s2.regs.get .rax = slot := by rw [S1,readStep H1.live];exact V1_rax
  obtain ⟨s3,S2⟩ : ∃ b, b = step (multiply) s2 := ⟨_,rfl⟩
  have mul2 := step_mul_reg .rcx 3 s2 H2.live
  change (step multiply s2).ms = none ∧ _ at mul2
  simp only [← S2,V2_rax,V2_rcx,pair] at mul2
  obtain ⟨live3,mem3,pc3,df3,fp3,V3_rax,V3_rdx,keep3⟩ := mul2
  have H3 : At e s3 10 e.cpu.mem := by
    exact H2.same (len := 3) live3 pc3 mem3 (fun g x _ z => keep3 g x z.2.2) df3 fp3
  have V3_rcx : s3.regs.get .rcx = duration := (keep3 _ (by decide) (by decide)).trans V2_rcx
  obtain ⟨s4,S3⟩ : ∃ b, b = step (full) s3 := ⟨_,rfl⟩
  have H4 : At e s4 17 e.cpu.mem := by
    rw [S3,fullStep _ H3.live]
    refine H3.same (len := 7) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V4_r9 : s4.regs.get .r9 = (-1 : Val) := by rw [S3,fullStep _ H3.live];rfl
  have V4_rax : s4.regs.get .rax = (slot : Val) * duration := by rw [S3,fullStep _ H3.live];exact V3_rax
  have V4_rcx : s4.regs.get .rcx = duration := by rw [S3,fullStep _ H3.live];exact V3_rcx
  have V4_rdx : s4.regs.get .rdx = high slot duration := by rw [S3,fullStep _ H3.live];exact V3_rdx
  obtain ⟨s5,S4⟩ : ∃ b, b = step (clear .r8) s4 := ⟨_,rfl⟩
  have H5 : At e s5 20 e.cpu.mem := by
    rw [S4,clearStep _ _ H4.live]
    refine H4.same (len := 3) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V5_r8 : s5.regs.get .r8 = (0 : Val) := by rw [S4,clearStep _ _ H4.live];rfl
  have V5_rax : s5.regs.get .rax = (slot : Val) * duration := by rw [S4,clearStep _ _ H4.live];exact V4_rax
  have V5_rcx : s5.regs.get .rcx = duration := by rw [S4,clearStep _ _ H4.live];exact V4_rcx
  have V5_rdx : s5.regs.get .rdx = high slot duration := by rw [S4,clearStep _ _ H4.live];exact V4_rdx
  have V5_r9 : s5.regs.get .r9 = (-1 : Val) := by rw [S4,clearStep _ _ H4.live];exact V4_r9
  obtain ⟨s6,S5⟩ : ∃ b, b = step (check) s5 := ⟨_,rfl⟩
  have H6 : At e s6 23 e.cpu.mem := by
    rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live]
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have C6 : Cc.eval .ne s6.flags = decide (high slot duration ≠ 0) := by
    rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live,checkFlag,V5_rdx]
  have V6_rax : s6.regs.get .rax = (slot : Val) * duration := by rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live];exact V5_rax
  have V6_rcx : s6.regs.get .rcx = duration := by rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live];exact V5_rcx
  have V6_rdx : s6.regs.get .rdx = high slot duration := by rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live];exact V5_rdx
  have V6_r9 : s6.regs.get .r9 = (-1 : Val) := by rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live];exact V5_r9
  have V6_r8 : s6.regs.get .r8 = (0 : Val) := by rw [S5,show step check s5 = _ from doTest s5 .rdx H5.live];exact V5_r8
  obtain ⟨s7,S6⟩ : ∃ b, b = step (choose .ne .rax .r9) s6 := ⟨_,rfl⟩
  have H7 : At e s7 27 e.cpu.mem := by
    rw [S6,chooseStep _ H6.live]
    refine H6.same (len := 4) H6.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V7_rax : s7.regs.get .rax = ms := by
    rw [S6,chooseStep _ H6.live,C6,chooseVal,V6_r9,V6_rax]
    by_cases h : high slot duration = 0 <;> simp only [ms,output,sample,product,ne_eq,h,ite_true,ite_false,not_true_eq_false,not_false_eq_true] <;> rfl
  have V7_rcx : s7.regs.get .rcx = duration := by rw [S6,chooseStep _ H6.live];exact V6_rcx
  have V7_rdx : s7.regs.get .rdx = high slot duration := by rw [S6,chooseStep _ H6.live];exact V6_rdx
  have V7_r9 : s7.regs.get .r9 = (-1 : Val) := by rw [S6,chooseStep _ H6.live];exact V6_r9
  have V7_r8 : s7.regs.get .r8 = (0 : Val) := by rw [S6,chooseStep _ H6.live];exact V6_r8
  obtain ⟨s8,S7⟩ : ∃ b, b = step (readWord .rcx .rdi 16 4) s7 := ⟨_,rfl⟩
  have H8 : At e s8 31 e.cpu.mem := by
    rw [S7,readStep H7.live]
    refine H7.same (len := 4) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr7 : s7.regs.get .rdi + addr 16 = addr (a.view+16) := by
    rw [H7.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V8_rcx : s8.regs.get .rcx = now := by
    rw [S7,readStep H7.live,Cpu.setRip_regs,setReg_q_same,ptr7,H7.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.sub (off := 16) (by decide))
  have obs7 : accessOf (readWord .rcx .rdi 16 4) s7 = [⟨false,addr (a.view+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr7
  have V8_rax : s8.regs.get .rax = ms := by rw [S7,readStep H7.live];exact V7_rax
  have V8_rdx : s8.regs.get .rdx = high slot duration := by rw [S7,readStep H7.live];exact V7_rdx
  have V8_r9 : s8.regs.get .r9 = (-1 : Val) := by rw [S7,readStep H7.live];exact V7_r9
  have V8_r8 : s8.regs.get .r8 = (0 : Val) := by rw [S7,readStep H7.live];exact V7_r8
  obtain ⟨s9,S8⟩ : ∃ b, b = step (readWord .rdx .rdi 24 4) s8 := ⟨_,rfl⟩
  have H9 : At e s9 35 e.cpu.mem := by
    rw [S8,readStep H8.live]
    refine H8.same (len := 4) H8.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  have ptr8 : s8.regs.get .rdi + addr 24 = addr (a.view+24) := by
    rw [H8.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V9_rdx : s9.regs.get .rdx = genesis := by
    rw [S8,readStep H8.live,Cpu.setRip_regs,setReg_q_same,ptr8,H8.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.sub (off := 24) (by decide))
  have obs8 : accessOf (readWord .rdx .rdi 24 4) s8 = [⟨false,addr (a.view+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr8
  have V9_rax : s9.regs.get .rax = ms := by rw [S8,readStep H8.live];exact V8_rax
  have V9_rcx : s9.regs.get .rcx = now := by rw [S8,readStep H8.live];exact V8_rcx
  have V9_r9 : s9.regs.get .r9 = (-1 : Val) := by rw [S8,readStep H8.live];exact V8_r9
  have V9_r8 : s9.regs.get .r8 = (0 : Val) := by rw [S8,readStep H8.live];exact V8_r8
  obtain ⟨s10,S9⟩ : ∃ b, b = step (diff .rdx) s9 := ⟨_,rfl⟩
  have H10 : At e s10 38 e.cpu.mem := by
    rw [S9,diffStep _ H9.live]
    refine H9.same (len := 3) H9.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have C10 : Cc.eval .b s10.flags = decide (now.toNat < genesis.toNat) := by
    rw [S9,diffStep _ H9.live]
    change Cc.eval .b (Flags.sub .q (s9.regs.get .rcx) (s9.regs.get .rdx) _) = _
    rw [ccBelow,V9_rcx,V9_rdx]
  have V10_rcx : s10.regs.get .rcx = now - genesis := by
    rw [S9,diffStep _ H9.live]
    change s9.regs.get .rcx - s9.regs.get .rdx = _
    rw [V9_rcx,V9_rdx]
  have V10_rax : s10.regs.get .rax = ms := by rw [S9,diffStep _ H9.live];exact V9_rax
  have V10_rdx : s10.regs.get .rdx = genesis := by rw [S9,diffStep _ H9.live];exact V9_rdx
  have V10_r9 : s10.regs.get .r9 = (-1 : Val) := by rw [S9,diffStep _ H9.live];exact V9_r9
  have V10_r8 : s10.regs.get .r8 = (0 : Val) := by rw [S9,diffStep _ H9.live];exact V9_r8
  obtain ⟨s11,S10⟩ : ∃ b, b = step (choose .b .rcx .r8) s10 := ⟨_,rfl⟩
  have H11 : At e s11 42 e.cpu.mem := by
    rw [S10,chooseStep _ H10.live]
    refine H10.same (len := 4) H10.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V11_rcx : s11.regs.get .rcx = elapsed := by
    rw [S10,chooseStep _ H10.live,C10,chooseVal,V10_r8,V10_rcx]
    rfl
  have V11_rax : s11.regs.get .rax = ms := by rw [S10,chooseStep _ H10.live];exact V10_rax
  have V11_rdx : s11.regs.get .rdx = genesis := by rw [S10,chooseStep _ H10.live];exact V10_rdx
  have V11_r9 : s11.regs.get .r9 = (-1 : Val) := by rw [S10,chooseStep _ H10.live];exact V10_r9
  have V11_r8 : s11.regs.get .r8 = (0 : Val) := by rw [S10,chooseStep _ H10.live];exact V10_r8
  obtain ⟨s12,S11⟩ : ∃ b, b = step (diff .rax) s11 := ⟨_,rfl⟩
  have H12 : At e s12 45 e.cpu.mem := by
    rw [S11,diffStep _ H11.live]
    refine H11.same (len := 3) H11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have C12 : Cc.eval .b s12.flags = decide (elapsed.toNat < ms.toNat) := by
    rw [S11,diffStep _ H11.live]
    change Cc.eval .b (Flags.sub .q (s11.regs.get .rcx) (s11.regs.get .rax) _) = _
    rw [ccBelow,V11_rcx,V11_rax]
  have V12_rcx : s12.regs.get .rcx = elapsed - ms := by
    rw [S11,diffStep _ H11.live]
    change s11.regs.get .rcx - s11.regs.get .rax = _
    rw [V11_rcx,V11_rax]
  have V12_rax : s12.regs.get .rax = ms := by rw [S11,diffStep _ H11.live];exact V11_rax
  have V12_rdx : s12.regs.get .rdx = genesis := by rw [S11,diffStep _ H11.live];exact V11_rdx
  have V12_r9 : s12.regs.get .r9 = (-1 : Val) := by rw [S11,diffStep _ H11.live];exact V11_r9
  have V12_r8 : s12.regs.get .r8 = (0 : Val) := by rw [S11,diffStep _ H11.live];exact V11_r8
  obtain ⟨s13,S12⟩ : ∃ b, b = step (choose .b .rcx .r8) s12 := ⟨_,rfl⟩
  have H13 : At e s13 49 e.cpu.mem := by
    rw [S12,chooseStep _ H12.live]
    refine H12.same (len := 4) H12.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V13_rcx : s13.regs.get .rcx = delta := by
    rw [S12,chooseStep _ H12.live,C12,chooseVal,V12_r8,V12_rcx]
    rfl
  have V13_rax : s13.regs.get .rax = ms := by rw [S12,chooseStep _ H12.live];exact V12_rax
  have V13_rdx : s13.regs.get .rdx = genesis := by rw [S12,chooseStep _ H12.live];exact V12_rdx
  have V13_r9 : s13.regs.get .r9 = (-1 : Val) := by rw [S12,chooseStep _ H12.live];exact V12_r9
  have V13_r8 : s13.regs.get .r8 = (0 : Val) := by rw [S12,chooseStep _ H12.live];exact V12_r8
  obtain ⟨s14,S13⟩ : ∃ b, b = step (scale) s13 := ⟨_,rfl⟩
  have H14 : At e s14 54 e.cpu.mem := by
    rw [S13,scaleStep _ H13.live]
    refine H13.same (len := 5) H13.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V14_rax : s14.regs.get .rax = 1000 := by rw [S13,scaleStep _ H13.live];rfl
  have V14_rcx : s14.regs.get .rcx = delta := by rw [S13,scaleStep _ H13.live];exact V13_rcx
  have V14_rdx : s14.regs.get .rdx = genesis := by rw [S13,scaleStep _ H13.live];exact V13_rdx
  have V14_r9 : s14.regs.get .r9 = (-1 : Val) := by rw [S13,scaleStep _ H13.live];exact V13_r9
  have V14_r8 : s14.regs.get .r8 = (0 : Val) := by rw [S13,scaleStep _ H13.live];exact V13_r8
  obtain ⟨s15,S14⟩ : ∃ b, b = step (multiply) s14 := ⟨_,rfl⟩
  have mul14 := step_mul_reg .rcx 3 s14 H14.live
  change (step multiply s14).ms = none ∧ _ at mul14
  simp only [← S14,V14_rax,V14_rcx,pair] at mul14
  obtain ⟨live15,mem15,pc15,df15,fp15,V15_rax,V15_rdx,keep15⟩ := mul14
  have H15 : At e s15 57 e.cpu.mem := by
    exact H14.same (len := 3) live15 pc15 mem15 (fun g x _ z => keep15 g x z.2.2) df15 fp15
  have V15_rcx : s15.regs.get .rcx = delta := (keep15 _ (by decide) (by decide)).trans V14_rcx
  have V15_r9 : s15.regs.get .r9 = (-1 : Val) := (keep15 _ (by decide) (by decide)).trans V14_r9
  have V15_r8 : s15.regs.get .r8 = (0 : Val) := (keep15 _ (by decide) (by decide)).trans V14_r8
  obtain ⟨s16,S15⟩ : ∃ b, b = step (check) s15 := ⟨_,rfl⟩
  have H16 : At e s16 60 e.cpu.mem := by
    rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live]
    refine H15.same (len := 3) H15.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have C16 : Cc.eval .ne s16.flags = decide (high 1000 delta ≠ 0) := by
    rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live,checkFlag,V15_rdx]
  have V16_rax : s16.regs.get .rax = (1000 : Val) * delta := by rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live];exact V15_rax
  have V16_rcx : s16.regs.get .rcx = delta := by rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live];exact V15_rcx
  have V16_rdx : s16.regs.get .rdx = high 1000 delta := by rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live];exact V15_rdx
  have V16_r9 : s16.regs.get .r9 = (-1 : Val) := by rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live];exact V15_r9
  have V16_r8 : s16.regs.get .r8 = (0 : Val) := by rw [S15,show step check s15 = _ from doTest s15 .rdx H15.live];exact V15_r8
  obtain ⟨s17,S16⟩ : ∃ b, b = step (choose .ne .rax .r9) s16 := ⟨_,rfl⟩
  have H17 : At e s17 64 e.cpu.mem := by
    rw [S16,chooseStep _ H16.live]
    refine H16.same (len := 4) H16.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V17_rax : s17.regs.get .rax = output m a 0 := by
    rw [S16,chooseStep _ H16.live,C16,chooseVal,V16_r9,V16_rax]
    rw [show high 1000 delta = high delta 1000 by simp only [high,Nat.mul_comm],BitVec.mul_comm]
    change (if high delta 1000 ≠ 0 then (-1 : Val) else delta * 1000) = product delta 1000
    by_cases h : high delta 1000 = 0 <;> simp [product,h]
  have V17_rcx : s17.regs.get .rcx = delta := by rw [S16,chooseStep _ H16.live];exact V16_rcx
  have V17_rdx : s17.regs.get .rdx = high 1000 delta := by rw [S16,chooseStep _ H16.live];exact V16_rdx
  have V17_r9 : s17.regs.get .r9 = (-1 : Val) := by rw [S16,chooseStep _ H16.live];exact V16_r9
  have V17_r8 : s17.regs.get .r8 = (0 : Val) := by rw [S16,chooseStep _ H16.live];exact V16_r8
  refine prepend ha H0 bytes (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr a.view,8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := readWord .rcx .rdi 8 4) rfl (by decide) S1
    rfl rfl rfl (items := [⟨false,addr (a.view+8),8⟩]) obs1 ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := multiply) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := full) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := clear .r8) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := check) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := choose .ne .rax .r9) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := readWord .rcx .rdi 16 4) rfl (by decide) S7
    rfl rfl rfl (items := [⟨false,addr (a.view+16),8⟩]) obs7 ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := readWord .rdx .rdi 24 4) rfl (by decide) S8
    rfl rfl rfl (items := [⟨false,addr (a.view+24),8⟩]) obs8 ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := diff .rdx) rfl (by decide) S9
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := choose .b .rcx .r8) rfl (by decide) S10
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := diff .rax) rfl (by decide) S11
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := choose .b .rcx .r8) rfl (by decide) S12
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := scale) rfl (by decide) S13
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := multiply) rfl (by decide) S14
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H15 (H15.memory.symm ▸ bytes) (op := check) rfl (by decide) S15
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H16 (H16.memory.symm ▸ bytes) (op := choose .ne .rax .r9) rfl (by decide) S16
    rfl rfl rfl (items := []) rfl ?_
  have f17 : Filled m a 0 s17.mem.read := by
    rw [H17.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have ptr17 : s17.regs.get .rsi + addr 0 = addr a.out := by
    rw [H17.regs _ (by decide) (by decide) (by decide),outputPtr,BitVec.add_zero]
  obtain ⟨s18,S17⟩ : ∃ t, t = step (writeWord .rax .rsi 0 3) s17 := ⟨_,rfl⟩
  have H18 : At e s18 67 s18.mem := by
    rw [S17,writeStep H17.live]
    refine ⟨H17.live,?_,rfl,H17.regs,H17.direction,H17.fp⟩
    change s17.rip + addr 3 = _
    rw [H17.pc,BitVec.add_assoc];rfl
  have f18 : Filled m a 1 s18.mem.read := by
    rw [S17,writeStep H17.live,ptr17,V17_rax]
    exact f17.next he (by decide)
      ⟨valueLt m a _,readLE_write8 s17.mem _ _ he.outFit⟩
      (writeSize_q_unchanged s17.mem _ _ he.outFit)
  have obs17 : accessOf (writeWord .rax .rsi 0 3) s17 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H17.regs _ (by decide) (by decide) (by decide)).trans outputPtr
  refine prepend ha H17 (H17.memory.symm ▸ bytes) (op := writeWord .rax .rsi 0 3) rfl (by decide) S17
    rfl rfl rfl (items := [⟨true,addr a.out,8⟩]) obs17 ?_
  obtain ⟨s19,S18⟩ : ∃ b, b = step zeroStatus s18 := ⟨_,rfl⟩
  obtain ⟨H19,v19⟩ := zeroed H18 S18
  exact prepend ha H18 (loaded ha f18.frame) (op := zeroStatus) rfl (by decide) S18
    rfl rfl rfl (items := []) rfl (done ha 69 rfl (by decide) s19 H19 0 v19 ⟨f18.finish he,f18.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 8) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 16) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 24) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := true) (he.outFit) (by decide) hp)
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
            steps := Nat.le_refl 20 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.AppMetDelay.ControlTrace (machine) controlExecution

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
      · change ¬Within 0x20038 32 p; unfold Within; omega
      · change ¬(Within 0x30000 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_app_met_delay
