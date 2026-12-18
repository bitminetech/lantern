import LanternReference.ProduceHealth
import LanternModels.X86_64.lantern_produce_healthImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_produce_health

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceHealth Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 20

abbrev imageBytes := lantern_produce_health.bytes0
private abbrev bodyLen := 72

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev diff : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rdx),3⟩
private abbrev compareWord (n : Val) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm n),4⟩
private abbrev kind : Instr := ⟨.mov .d (.reg .r9) (.imm 1),6⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private abbrev testId : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, clear .r8, [0x45,0x31,0xc0]),
   (6, kind, [0x41,0xb9,0x01,0x00,0x00,0x00]),
   (12, readWord .rdx .rdi 8 4, [0x48,0x8b,0x57,0x08]),
   (16, diff, [0x48,0x29,0xd0]),
   (19, choose .b .rax .r8, [0x49,0x0f,0x42,0xc0]),
   (23, compareWord 5, [0x48,0x83,0xf8,0x05]),
   (27, choose .ae .r9 .r8, [0x4d,0x0f,0x43,0xc8]),
   (31, readWord .rax .rdi 16 4, [0x48,0x8b,0x47,0x10]),
   (35, readWord .rdx .rdi 24 4, [0x48,0x8b,0x57,0x18]),
   (39, diff, [0x48,0x29,0xd0]),
   (42, choose .b .rax .r8, [0x49,0x0f,0x42,0xc0]),
   (46, compareWord 4, [0x48,0x83,0xf8,0x04]),
   (50, choose .ae .r9 .r8, [0x4d,0x0f,0x43,0xc8]),
   (54, readWord .rax .rdi 32 4, [0x48,0x8b,0x47,0x20]),
   (58, compareWord 9, [0x48,0x83,0xf8,0x09]),
   (62, choose .ae .r9 .r8, [0x4d,0x0f,0x43,0xc8]),
   (66, writeWord .r9 .rsi 0 3, [0x4c,0x89,0x0e]),
   (69, zeroStatus, [0x31,0xc0]),
   (71, returnInstr, [0xc3])]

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


private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem kindStep (s : Cpu) (h : Live s)  :
    step kind s = next (put s .r9 1) 6 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,
    Flags.subResult] <;> rfl

private theorem diffStep (s : Cpu) (h : Live s) :
    step diff s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rdx) s.flags)).setReg .q .rax
        (s.regs.get .rax - s.regs.get .rdx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,diff,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult]

private theorem cmpStep (n : Val) (s : Cpu) (h : Live s) :
    step (compareWord n) s = next {s with flags := Flags.sub .q (s.regs.get .rax) n s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,
    Flags.subResult] <;> rfl

private theorem clip (x y : Val) :
    (if x < y then 0 else x - y).toNat = x.toNat - y.toNat := by
  split <;> simp only [BitVec.lt_def,BitVec.toNat_sub,show (0 : Val).toNat = 0 by rfl] at * <;> omega

private theorem policy (x y u v z : Val) :
    (if z < 9 then if (if u < v then 0 else u - v) < 4 then
      if (if x < y then 0 else x - y) < 5 then 1 else 0 else 0 else 0) = decideHealth x y u v z := by
  have lt (a b : Val) : a < b ↔ a.toNat < b.toNat := BitVec.lt_def
  simp only [lt z 9,lt (if u < v then 0 else u - v) 4,lt (if x < y then 0 else x - y) 5,clip,decideHealth,show (9 : Val).toNat = 9 by rfl,show (4 : Val).toNat = 4 by rfl,
      show (5 : Val).toNat = 5 by rfl]
  repeat' first | rfl | split | omega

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
   ⟨false,addr (a.view+32),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])


  have output : e.cpu.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  let ident := addr (u64At m a.view)
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V1_rax : s1.regs.get .rax = ident := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 0 < 5))
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr a.view,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H0.regs _ (by decide) (by decide) (by decide)).trans input
  obtain ⟨s2,S1⟩ : ∃ b, b = step (clear .r8) s1 := ⟨_,rfl⟩
  have H2 : At e s2 6 e.cpu.mem := by
    rw [S1,clearStep _ _ H1.live]
    refine H1.same (len := 3) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V2_rax : s2.regs.get .rax = ident := by
    rw [S1,clearStep _ _ H1.live];exact V1_rax
  have V2_r8 : s2.regs.get .r8 = 0 := by rw [S1,clearStep _ _ H1.live];rfl
  obtain ⟨s3,S2⟩ : ∃ b, b = step (kind) s2 := ⟨_,rfl⟩
  have H3 : At e s3 12 e.cpu.mem := by
    rw [S2,kindStep _ H2.live]
    refine H2.same (len := 6) H2.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V3_rax : s3.regs.get .rax = ident := by
    rw [S2,kindStep _ H2.live];exact V2_rax
  have V3_r8 : s3.regs.get .r8 = 0 := by
    rw [S2,kindStep _ H2.live];exact V2_r8
  have V3_r9 : s3.regs.get .r9 = 1 := by rw [S2,kindStep _ H2.live];rfl
  obtain ⟨s4,S3⟩ : ∃ b, b = step (readWord .rdx .rdi 8 4) s3 := ⟨_,rfl⟩
  have H4 : At e s4 16 e.cpu.mem := by
    rw [S3,readStep H3.live]
    refine H3.same (len := 4) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  have V4_rax : s4.regs.get .rax = ident := by
    rw [S3,readStep H3.live];exact V3_rax
  have V4_r8 : s4.regs.get .r8 = 0 := by
    rw [S3,readStep H3.live];exact V3_r8
  have V4_r9 : s4.regs.get .r9 = 1 := by
    rw [S3,readStep H3.live];exact V3_r9
  let head := addr (u64At m (a.view+8))
  have ptr3 : s3.regs.get .rdi + addr 8 = addr (a.view+8) := by
    rw [H3.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V4_rdx : s4.regs.get .rdx = head := by
    rw [S3,readStep H3.live,Cpu.setRip_regs,setReg_q_same,ptr3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 1 < 5))
  have obs3 : accessOf (readWord .rdx .rdi 8 4) s3 = [⟨false,addr (a.view+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr3
  obtain ⟨s5,S4⟩ : ∃ b, b = step (diff) s4 := ⟨_,rfl⟩
  have H5 : At e s5 19 e.cpu.mem := by
    rw [S4,diffStep _ H4.live]
    refine H4.same (len := 3) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V5_r8 : s5.regs.get .r8 = 0 := by
    rw [S4,diffStep _ H4.live];exact V4_r8
  have V5_r9 : s5.regs.get .r9 = 1 := by
    rw [S4,diffStep _ H4.live];exact V4_r9
  have C5 : Cc.b.eval s5.flags = decide (ident < head) := by
    rw [S4,diffStep _ H4.live]
    change Cc.b.eval (Flags.sub .q (s4.regs.get .rax) (s4.regs.get .rdx) s4.flags) = _
    rw [ccBelow,V4_rax,V4_rdx]
  let distance := ident - head
  have V5_rax : s5.regs.get .rax = distance := by
    rw [S4,diffStep _ H4.live,Cpu.setRip_regs,setReg_q_same,V4_rax,V4_rdx]
  obtain ⟨s6,S5⟩ : ∃ b, b = step (choose .b .rax .r8) s5 := ⟨_,rfl⟩
  have H6 : At e s6 23 e.cpu.mem := by
    rw [S5,chooseStep _ H5.live]
    refine H5.same (len := 4) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V6_r8 : s6.regs.get .r8 = 0 := by
    rw [S5,chooseStep _ H5.live];exact V5_r8
  have V6_r9 : s6.regs.get .r9 = 1 := by
    rw [S5,chooseStep _ H5.live];exact V5_r9
  let gap : Val := if ident < head then 0 else distance
  have V6_rax : s6.regs.get .rax = gap := by
    rw [S5,chooseStep _ H5.live]
    change (if Cc.b.eval s5.flags then s5.regs.get .r8 else s5.regs.get .rax) = _
    rw [C5,V5_r8,V5_rax]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,gap]
  obtain ⟨s7,S6⟩ : ∃ b, b = step (compareWord 5) s6 := ⟨_,rfl⟩
  have H7 : At e s7 27 e.cpu.mem := by
    rw [S6,cmpStep 5 _ H6.live]
    refine H6.same (len := 4) H6.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V7_rax : s7.regs.get .rax = gap := by
    rw [S6,cmpStep 5 _ H6.live];exact V6_rax
  have V7_r8 : s7.regs.get .r8 = 0 := by
    rw [S6,cmpStep 5 _ H6.live];exact V6_r8
  have V7_r9 : s7.regs.get .r9 = 1 := by
    rw [S6,cmpStep 5 _ H6.live];exact V6_r9
  have C7 : Cc.b.eval s7.flags = decide (gap < 5) := by
    rw [S6,cmpStep 5 _ H6.live]
    change Cc.b.eval (Flags.sub .q (s6.regs.get .rax) 5 s6.flags) = _
    rw [ccBelow,V6_rax]
  obtain ⟨s8,S7⟩ : ∃ b, b = step (choose .ae .r9 .r8) s7 := ⟨_,rfl⟩
  have H8 : At e s8 31 e.cpu.mem := by
    rw [S7,chooseStep _ H7.live]
    refine H7.same (len := 4) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V8_r8 : s8.regs.get .r8 = 0 := by
    rw [S7,chooseStep _ H7.live];exact V7_r8
  let live : Val := if gap < 5 then 1 else 0
  have V8_r9 : s8.regs.get .r9 = live := by
    rw [S7,chooseStep _ H7.live]
    change (if !Cc.b.eval s7.flags then s7.regs.get .r8 else s7.regs.get .r9) = _
    rw [C7,V7_r8,V7_r9]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,live]
  obtain ⟨s9,S8⟩ : ∃ b, b = step (readWord .rax .rdi 16 4) s8 := ⟨_,rfl⟩
  have H9 : At e s9 35 e.cpu.mem := by
    rw [S8,readStep H8.live]
    refine H8.same (len := 4) H8.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V9_r8 : s9.regs.get .r8 = 0 := by
    rw [S8,readStep H8.live];exact V8_r8
  have V9_r9 : s9.regs.get .r9 = live := by
    rw [S8,readStep H8.live];exact V8_r9
  let epoch := addr (u64At m (a.view+16))
  have ptr8 : s8.regs.get .rdi + addr 16 = addr (a.view+16) := by
    rw [H8.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V9_rax : s9.regs.get .rax = epoch := by
    rw [S8,readStep H8.live,Cpu.setRip_regs,setReg_q_same,ptr8,H8.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 2 < 5))
  have obs8 : accessOf (readWord .rax .rdi 16 4) s8 = [⟨false,addr (a.view+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr8
  obtain ⟨s10,S9⟩ : ∃ b, b = step (readWord .rdx .rdi 24 4) s9 := ⟨_,rfl⟩
  have H10 : At e s10 39 e.cpu.mem := by
    rw [S9,readStep H9.live]
    refine H9.same (len := 4) H9.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  have V10_rax : s10.regs.get .rax = epoch := by
    rw [S9,readStep H9.live];exact V9_rax
  have V10_r8 : s10.regs.get .r8 = 0 := by
    rw [S9,readStep H9.live];exact V9_r8
  have V10_r9 : s10.regs.get .r9 = live := by
    rw [S9,readStep H9.live];exact V9_r9
  let fin := addr (u64At m (a.view+24))
  have ptr9 : s9.regs.get .rdi + addr 24 = addr (a.view+24) := by
    rw [H9.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V10_rdx : s10.regs.get .rdx = fin := by
    rw [S9,readStep H9.live,Cpu.setRip_regs,setReg_q_same,ptr9,H9.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 3 < 5))
  have obs9 : accessOf (readWord .rdx .rdi 24 4) s9 = [⟨false,addr (a.view+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr9
  obtain ⟨s11,S10⟩ : ∃ b, b = step (diff) s10 := ⟨_,rfl⟩
  have H11 : At e s11 42 e.cpu.mem := by
    rw [S10,diffStep _ H10.live]
    refine H10.same (len := 3) H10.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V11_r8 : s11.regs.get .r8 = 0 := by
    rw [S10,diffStep _ H10.live];exact V10_r8
  have V11_r9 : s11.regs.get .r9 = live := by
    rw [S10,diffStep _ H10.live];exact V10_r9
  have C11 : Cc.b.eval s11.flags = decide (epoch < fin) := by
    rw [S10,diffStep _ H10.live]
    change Cc.b.eval (Flags.sub .q (s10.regs.get .rax) (s10.regs.get .rdx) s10.flags) = _
    rw [ccBelow,V10_rax,V10_rdx]
  let elapsed := epoch - fin
  have V11_rax : s11.regs.get .rax = elapsed := by
    rw [S10,diffStep _ H10.live,Cpu.setRip_regs,setReg_q_same,V10_rax,V10_rdx]
  obtain ⟨s12,S11⟩ : ∃ b, b = step (choose .b .rax .r8) s11 := ⟨_,rfl⟩
  have H12 : At e s12 46 e.cpu.mem := by
    rw [S11,chooseStep _ H11.live]
    refine H11.same (len := 4) H11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V12_r8 : s12.regs.get .r8 = 0 := by
    rw [S11,chooseStep _ H11.live];exact V11_r8
  have V12_r9 : s12.regs.get .r9 = live := by
    rw [S11,chooseStep _ H11.live];exact V11_r9
  let lag : Val := if epoch < fin then 0 else elapsed
  have V12_rax : s12.regs.get .rax = lag := by
    rw [S11,chooseStep _ H11.live]
    change (if Cc.b.eval s11.flags then s11.regs.get .r8 else s11.regs.get .rax) = _
    rw [C11,V11_r8,V11_rax]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,lag]
  obtain ⟨s13,S12⟩ : ∃ b, b = step (compareWord 4) s12 := ⟨_,rfl⟩
  have H13 : At e s13 50 e.cpu.mem := by
    rw [S12,cmpStep 4 _ H12.live]
    refine H12.same (len := 4) H12.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V13_rax : s13.regs.get .rax = lag := by
    rw [S12,cmpStep 4 _ H12.live];exact V12_rax
  have V13_r8 : s13.regs.get .r8 = 0 := by
    rw [S12,cmpStep 4 _ H12.live];exact V12_r8
  have V13_r9 : s13.regs.get .r9 = live := by
    rw [S12,cmpStep 4 _ H12.live];exact V12_r9
  have C13 : Cc.b.eval s13.flags = decide (lag < 4) := by
    rw [S12,cmpStep 4 _ H12.live]
    change Cc.b.eval (Flags.sub .q (s12.regs.get .rax) 4 s12.flags) = _
    rw [ccBelow,V12_rax]
  obtain ⟨s14,S13⟩ : ∃ b, b = step (choose .ae .r9 .r8) s13 := ⟨_,rfl⟩
  have H14 : At e s14 54 e.cpu.mem := by
    rw [S13,chooseStep _ H13.live]
    refine H13.same (len := 4) H13.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V14_r8 : s14.regs.get .r8 = 0 := by
    rw [S13,chooseStep _ H13.live];exact V13_r8
  let recent : Val := if lag < 4 then live else 0
  have V14_r9 : s14.regs.get .r9 = recent := by
    rw [S13,chooseStep _ H13.live]
    change (if !Cc.b.eval s13.flags then s13.regs.get .r8 else s13.regs.get .r9) = _
    rw [C13,V13_r8,V13_r9]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,recent]
  obtain ⟨s15,S14⟩ : ∃ b, b = step (readWord .rax .rdi 32 4) s14 := ⟨_,rfl⟩
  have H15 : At e s15 58 e.cpu.mem := by
    rw [S14,readStep H14.live]
    refine H14.same (len := 4) H14.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V15_r8 : s15.regs.get .r8 = 0 := by
    rw [S14,readStep H14.live];exact V14_r8
  have V15_r9 : s15.regs.get .r9 = recent := by
    rw [S14,readStep H14.live];exact V14_r9
  let skips := addr (u64At m (a.view+32))
  have ptr14 : s14.regs.get .rdi + addr 32 = addr (a.view+32) := by
    rw [H14.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V15_rax : s15.regs.get .rax = skips := by
    rw [S14,readStep H14.live,Cpu.setRip_regs,setReg_q_same,ptr14,H14.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 4 < 5))
  have obs14 : accessOf (readWord .rax .rdi 32 4) s14 = [⟨false,addr (a.view+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr14
  obtain ⟨s16,S15⟩ : ∃ b, b = step (compareWord 9) s15 := ⟨_,rfl⟩
  have H16 : At e s16 62 e.cpu.mem := by
    rw [S15,cmpStep 9 _ H15.live]
    refine H15.same (len := 4) H15.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V16_rax : s16.regs.get .rax = skips := by
    rw [S15,cmpStep 9 _ H15.live];exact V15_rax
  have V16_r8 : s16.regs.get .r8 = 0 := by
    rw [S15,cmpStep 9 _ H15.live];exact V15_r8
  have V16_r9 : s16.regs.get .r9 = recent := by
    rw [S15,cmpStep 9 _ H15.live];exact V15_r9
  have C16 : Cc.b.eval s16.flags = decide (skips < 9) := by
    rw [S15,cmpStep 9 _ H15.live]
    change Cc.b.eval (Flags.sub .q (s15.regs.get .rax) 9 s15.flags) = _
    rw [ccBelow,V15_rax]
  obtain ⟨s17,S16⟩ : ∃ b, b = step (choose .ae .r9 .r8) s16 := ⟨_,rfl⟩
  have H17 : At e s17 66 e.cpu.mem := by
    rw [S16,chooseStep _ H16.live]
    refine H16.same (len := 4) H16.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  let flag : Val := if skips < 9 then recent else 0
  have V17_r9 : s17.regs.get .r9 = flag := by
    rw [S16,chooseStep _ H16.live]
    change (if !Cc.b.eval s16.flags then s16.regs.get .r8 else s16.regs.get .r9) = _
    rw [C16,V16_r8,V16_r9]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,flag]
  have gate : s17.regs.get .r9 = addr (value m a 0) := by
    simp only [value,word,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact V17_r9.trans (policy ident head epoch fin skips)
  refine prepend ha H0 bytes (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr a.view,8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := clear .r8) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := kind) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := readWord .rdx .rdi 8 4) rfl (by decide) S3
    rfl rfl rfl (items := [⟨false,addr (a.view+8),8⟩]) obs3 ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := diff) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := choose .b .rax .r8) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := compareWord 5) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := choose .ae .r9 .r8) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := readWord .rax .rdi 16 4) rfl (by decide) S8
    rfl rfl rfl (items := [⟨false,addr (a.view+16),8⟩]) obs8 ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := readWord .rdx .rdi 24 4) rfl (by decide) S9
    rfl rfl rfl (items := [⟨false,addr (a.view+24),8⟩]) obs9 ?_
  refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := diff) rfl (by decide) S10
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := choose .b .rax .r8) rfl (by decide) S11
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := compareWord 4) rfl (by decide) S12
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := choose .ae .r9 .r8) rfl (by decide) S13
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := readWord .rax .rdi 32 4) rfl (by decide) S14
    rfl rfl rfl (items := [⟨false,addr (a.view+32),8⟩]) obs14 ?_
  refine prepend ha H15 (H15.memory.symm ▸ bytes) (op := compareWord 9) rfl (by decide) S15
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H16 (H16.memory.symm ▸ bytes) (op := choose .ae .r9 .r8) rfl (by decide) S16
    rfl rfl rfl (items := []) rfl ?_
  have f17 : Filled m a 0 s17.mem.read := by
    rw [H17.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have ptr17 : s17.regs.get .rsi + addr 0 = addr (cell a 0) := by
    rw [H17.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  obtain ⟨s18,S17⟩ : ∃ t, t = step (writeWord .r9 .rsi 0 3) s17 := ⟨_,rfl⟩
  have H18 : At e s18 69 s18.mem := by
    rw [S17,writeStep H17.live]
    refine ⟨H17.live,?_,rfl,H17.regs,H17.direction,H17.fp⟩
    change s17.rip + addr 3 = _
    rw [H17.pc,BitVec.add_assoc];rfl
  have f18 : Filled m a 1 s18.mem.read := by
    rw [S17,writeStep H17.live]
    change Filled _ _ _ (s17.mem.writeSize .q _ _).read
    rw [ptr17,gate]
    have hf := he.wordFit (by decide : 0 < 1)
    exact f17.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s17.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s17.mem _ _ hf)
  have obs17 : accessOf (writeWord .r9 .rsi 0 3) s17 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H17.regs _ (by decide) (by decide) (by decide)).trans output
  refine prepend ha H17 (H17.memory.symm ▸ bytes) (op := writeWord .r9 .rsi 0 3) rfl (by decide) S17
    rfl rfl rfl (items := [⟨true,addr a.out,8⟩]) obs17 ?_
  obtain ⟨s19,S18⟩ : ∃ b, b = step zeroStatus s18 := ⟨_,rfl⟩
  obtain ⟨H19,v19⟩ := zeroed H18 S18
  exact prepend ha H18 (loaded ha f18.frame) (op := zeroStatus) rfl (by decide) S18
    rfl rfl rfl (items := []) rfl (done ha 71 rfl (by decide) s19 H19 0 v19 ⟨f18.finish he,f18.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 8) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 16) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 24) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 32) (len := 8) (w := false) (he.viewFit) (by decide) hp)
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

abbrev ControlTrace : Prop := Lantern.Reference.ProduceHealth.ControlTrace (machine) controlExecution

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
      · change ¬Within 0x20038 40 p; unfold Within; omega
      · change ¬(Within 0x30000 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_produce_health
