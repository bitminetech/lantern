import LanternReference.NodeGossipState
import LanternModels.X86_64.lantern_node_gossip_stateImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_gossip_state

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeGossipState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 23

abbrev imageBytes := lantern_node_gossip_state.bytes0
private abbrev bodyLen := 81

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev two : Instr := ⟨.mov .d (.reg .rcx) (.imm 2),5⟩
private abbrev oneIndex : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private abbrev testId (g : GPR) : Instr := ⟨.bin .test .q (.reg g) (.reg g),3⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, clear .r8, [0x45,0x31,0xc0]),
   (6, readWord .r9 .rdi 8 4, [0x4c,0x8b,0x4f,0x08]),
   (10, testId .rax, [0x48,0x85,0xc0]),
   (13, choose .ne .r9 .r8, [0x4d,0x0f,0x45,0xc8]),
   (17, readWord .rdx .rdi 16 4, [0x48,0x8b,0x57,0x10]),
   (21, readWord .rcx .rdi 24 4, [0x48,0x8b,0x4f,0x18]),
   (25, testId .rdx, [0x48,0x85,0xd2]),
   (28, choose .ne .rcx .r8, [0x49,0x0f,0x45,0xc8]),
   (32, testId .r9, [0x4d,0x85,0xc9]),
   (35, choose .e .r9 .rcx, [0x4c,0x0f,0x44,0xc9]),
   (39, two, [0xb9,0x02,0x00,0x00,0x00]),
   (44, oneIndex, [0xb8,0x01,0x00,0x00,0x00]),
   (49, readWord .rdx .rdi 40 4, [0x48,0x8b,0x57,0x28]),
   (53, testId .rdx, [0x48,0x85,0xd2]),
   (56, choose .e .rcx .rax, [0x48,0x0f,0x44,0xc8]),
   (60, readWord .rdx .rdi 32 4, [0x48,0x8b,0x57,0x20]),
   (64, testId .rdx, [0x48,0x85,0xd2]),
   (67, choose .e .rcx .r8, [0x49,0x0f,0x44,0xc8]),
   (71, writeWord .r9 .rsi 0 3, [0x4c,0x89,0x0e]),
   (74, writeWord .rcx .rsi 8 4, [0x48,0x89,0x4e,0x08]),
   (78, zeroStatus, [0x31,0xc0]),
   (80, returnInstr, [0xc3])]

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


private theorem twoStep (s : Cpu) (h : Live s)  :
    step two s = next (put s .rcx 2) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,
    Flags.subResult] <;> rfl

private theorem oneIndexStep (s : Cpu) (h : Live s)  :
    step oneIndex s = next (put s .rax 1) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,
    Flags.subResult] <;> rfl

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
   ⟨false,addr (a.view+40),8⟩,
   ⟨false,addr (a.view+32),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨true,addr (a.out+8),8⟩,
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
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 0 < 6))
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
  obtain ⟨s3,S2⟩ : ∃ b, b = step (readWord .r9 .rdi 8 4) s2 := ⟨_,rfl⟩
  have H3 : At e s3 10 e.cpu.mem := by
    rw [S2,readStep H2.live]
    refine H2.same (len := 4) H2.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V3_rax : s3.regs.get .rax = ident := by
    rw [S2,readStep H2.live];exact V2_rax
  have V3_r8 : s3.regs.get .r8 = 0 := by
    rw [S2,readStep H2.live];exact V2_r8
  let id0 := addr (u64At m (a.view+8))
  have ptr2 : s2.regs.get .rdi + addr 8 = addr (a.view+8) := by
    rw [H2.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V3_r9 : s3.regs.get .r9 = id0 := by
    rw [S2,readStep H2.live,Cpu.setRip_regs,setReg_q_same,ptr2,H2.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 1 < 6))
  have obs2 : accessOf (readWord .r9 .rdi 8 4) s2 = [⟨false,addr (a.view+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr2
  obtain ⟨s4,S3⟩ : ∃ b, b = step (testId .rax) s3 := ⟨_,rfl⟩
  have H4 : At e s4 13 e.cpu.mem := by
    rw [S3,show step (testId .rax) s3 = _ from doTest s3 .rax H3.live]
    refine H3.same (len := 3) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V4_rax : s4.regs.get .rax = ident := by
    rw [S3,show step (testId .rax) s3 = _ from doTest s3 .rax H3.live];exact V3_rax
  have V4_r8 : s4.regs.get .r8 = 0 := by
    rw [S3,show step (testId .rax) s3 = _ from doTest s3 .rax H3.live];exact V3_r8
  have V4_r9 : s4.regs.get .r9 = id0 := by
    rw [S3,show step (testId .rax) s3 = _ from doTest s3 .rax H3.live];exact V3_r9
  have C4 : Cc.e.eval s4.flags = decide (ident = 0) := by
    rw [S3,show step (testId .rax) s3 = _ from doTest s3 .rax H3.live,testFlag,V3_rax]
  obtain ⟨s5,S4⟩ : ∃ b, b = step (choose .ne .r9 .r8) s4 := ⟨_,rfl⟩
  have H5 : At e s5 17 e.cpu.mem := by
    rw [S4,chooseStep _ H4.live]
    refine H4.same (len := 4) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V5_r8 : s5.regs.get .r8 = 0 := by
    rw [S4,chooseStep _ H4.live];exact V4_r8
  let h0 : Val := if ident = 0 then id0 else 0
  have V5_r9 : s5.regs.get .r9 = h0 := by
    rw [S4,chooseStep _ H4.live]
    change (if !Cc.e.eval s4.flags then s4.regs.get .r8 else s4.regs.get .r9) = _
    rw [C4,V4_r8,V4_r9]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,h0]
  obtain ⟨s6,S5⟩ : ∃ b, b = step (readWord .rdx .rdi 16 4) s5 := ⟨_,rfl⟩
  have H6 : At e s6 21 e.cpu.mem := by
    rw [S5,readStep H5.live]
    refine H5.same (len := 4) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  have V6_r8 : s6.regs.get .r8 = 0 := by
    rw [S5,readStep H5.live];exact V5_r8
  have V6_r9 : s6.regs.get .r9 = h0 := by
    rw [S5,readStep H5.live];exact V5_r9
  let d1 := addr (u64At m (a.view+16))
  have ptr5 : s5.regs.get .rdi + addr 16 = addr (a.view+16) := by
    rw [H5.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V6_rdx : s6.regs.get .rdx = d1 := by
    rw [S5,readStep H5.live,Cpu.setRip_regs,setReg_q_same,ptr5,H5.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 2 < 6))
  have obs5 : accessOf (readWord .rdx .rdi 16 4) s5 = [⟨false,addr (a.view+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr5
  obtain ⟨s7,S6⟩ : ∃ b, b = step (readWord .rcx .rdi 24 4) s6 := ⟨_,rfl⟩
  have H7 : At e s7 25 e.cpu.mem := by
    rw [S6,readStep H6.live]
    refine H6.same (len := 4) H6.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V7_r8 : s7.regs.get .r8 = 0 := by
    rw [S6,readStep H6.live];exact V6_r8
  have V7_r9 : s7.regs.get .r9 = h0 := by
    rw [S6,readStep H6.live];exact V6_r9
  have V7_rdx : s7.regs.get .rdx = d1 := by
    rw [S6,readStep H6.live];exact V6_rdx
  let id1 := addr (u64At m (a.view+24))
  have ptr6 : s6.regs.get .rdi + addr 24 = addr (a.view+24) := by
    rw [H6.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V7_rcx : s7.regs.get .rcx = id1 := by
    rw [S6,readStep H6.live,Cpu.setRip_regs,setReg_q_same,ptr6,H6.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 3 < 6))
  have obs6 : accessOf (readWord .rcx .rdi 24 4) s6 = [⟨false,addr (a.view+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr6
  obtain ⟨s8,S7⟩ : ∃ b, b = step (testId .rdx) s7 := ⟨_,rfl⟩
  have H8 : At e s8 28 e.cpu.mem := by
    rw [S7,show step (testId .rdx) s7 = _ from doTest s7 .rdx H7.live]
    refine H7.same (len := 3) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V8_r8 : s8.regs.get .r8 = 0 := by
    rw [S7,show step (testId .rdx) s7 = _ from doTest s7 .rdx H7.live];exact V7_r8
  have V8_r9 : s8.regs.get .r9 = h0 := by
    rw [S7,show step (testId .rdx) s7 = _ from doTest s7 .rdx H7.live];exact V7_r9
  have V8_rdx : s8.regs.get .rdx = d1 := by
    rw [S7,show step (testId .rdx) s7 = _ from doTest s7 .rdx H7.live];exact V7_rdx
  have V8_rcx : s8.regs.get .rcx = id1 := by
    rw [S7,show step (testId .rdx) s7 = _ from doTest s7 .rdx H7.live];exact V7_rcx
  have C8 : Cc.e.eval s8.flags = decide (d1 = 0) := by
    rw [S7,show step (testId .rdx) s7 = _ from doTest s7 .rdx H7.live,testFlag,V7_rdx]
  obtain ⟨s9,S8⟩ : ∃ b, b = step (choose .ne .rcx .r8) s8 := ⟨_,rfl⟩
  have H9 : At e s9 32 e.cpu.mem := by
    rw [S8,chooseStep _ H8.live]
    refine H8.same (len := 4) H8.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V9_r8 : s9.regs.get .r8 = 0 := by
    rw [S8,chooseStep _ H8.live];exact V8_r8
  have V9_r9 : s9.regs.get .r9 = h0 := by
    rw [S8,chooseStep _ H8.live];exact V8_r9
  let h1 : Val := if d1 = 0 then id1 else 0
  have V9_rcx : s9.regs.get .rcx = h1 := by
    rw [S8,chooseStep _ H8.live]
    change (if !Cc.e.eval s8.flags then s8.regs.get .r8 else s8.regs.get .rcx) = _
    rw [C8,V8_r8,V8_rcx]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,h1]
  obtain ⟨s10,S9⟩ : ∃ b, b = step (testId .r9) s9 := ⟨_,rfl⟩
  have H10 : At e s10 35 e.cpu.mem := by
    rw [S9,show step (testId .r9) s9 = _ from doTest s9 .r9 H9.live]
    refine H9.same (len := 3) H9.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V10_r8 : s10.regs.get .r8 = 0 := by
    rw [S9,show step (testId .r9) s9 = _ from doTest s9 .r9 H9.live];exact V9_r8
  have V10_r9 : s10.regs.get .r9 = h0 := by
    rw [S9,show step (testId .r9) s9 = _ from doTest s9 .r9 H9.live];exact V9_r9
  have V10_rcx : s10.regs.get .rcx = h1 := by
    rw [S9,show step (testId .r9) s9 = _ from doTest s9 .r9 H9.live];exact V9_rcx
  have C10 : Cc.e.eval s10.flags = decide (h0 = 0) := by
    rw [S9,show step (testId .r9) s9 = _ from doTest s9 .r9 H9.live,testFlag,V9_r9]
  obtain ⟨s11,S10⟩ : ∃ b, b = step (choose .e .r9 .rcx) s10 := ⟨_,rfl⟩
  have H11 : At e s11 39 e.cpu.mem := by
    rw [S10,chooseStep _ H10.live]
    refine H10.same (len := 4) H10.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have V11_r8 : s11.regs.get .r8 = 0 := by
    rw [S10,chooseStep _ H10.live];exact V10_r8
  have V11_rcx : s11.regs.get .rcx = h1 := by
    rw [S10,chooseStep _ H10.live];exact V10_rcx
  let matchId : Val := if h0 = 0 then h1 else h0
  have V11_r9 : s11.regs.get .r9 = matchId := by
    rw [S10,chooseStep _ H10.live]
    change (if Cc.e.eval s10.flags then s10.regs.get .rcx else s10.regs.get .r9) = _
    rw [C10,V10_rcx,V10_r9]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,matchId]
  obtain ⟨s12,S11⟩ : ∃ b, b = step (two) s11 := ⟨_,rfl⟩
  have H12 : At e s12 44 e.cpu.mem := by
    rw [S11,twoStep _ H11.live]
    refine H11.same (len := 5) H11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V12_r8 : s12.regs.get .r8 = 0 := by
    rw [S11,twoStep _ H11.live];exact V11_r8
  have V12_r9 : s12.regs.get .r9 = matchId := by
    rw [S11,twoStep _ H11.live];exact V11_r9
  have V12_rcx : s12.regs.get .rcx = 2 := by rw [S11,twoStep _ H11.live];rfl
  obtain ⟨s13,S12⟩ : ∃ b, b = step (oneIndex) s12 := ⟨_,rfl⟩
  have H13 : At e s13 49 e.cpu.mem := by
    rw [S12,oneIndexStep _ H12.live]
    refine H12.same (len := 5) H12.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V13_r8 : s13.regs.get .r8 = 0 := by
    rw [S12,oneIndexStep _ H12.live];exact V12_r8
  have V13_r9 : s13.regs.get .r9 = matchId := by
    rw [S12,oneIndexStep _ H12.live];exact V12_r9
  have V13_rcx : s13.regs.get .rcx = 2 := by
    rw [S12,oneIndexStep _ H12.live];exact V12_rcx
  have V13_rax : s13.regs.get .rax = 1 := by rw [S12,oneIndexStep _ H12.live];rfl
  obtain ⟨s14,S13⟩ : ∃ b, b = step (readWord .rdx .rdi 40 4) s13 := ⟨_,rfl⟩
  have H14 : At e s14 53 e.cpu.mem := by
    rw [S13,readStep H13.live]
    refine H13.same (len := 4) H13.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  have V14_rax : s14.regs.get .rax = 1 := by
    rw [S13,readStep H13.live];exact V13_rax
  have V14_r8 : s14.regs.get .r8 = 0 := by
    rw [S13,readStep H13.live];exact V13_r8
  have V14_r9 : s14.regs.get .r9 = matchId := by
    rw [S13,readStep H13.live];exact V13_r9
  have V14_rcx : s14.regs.get .rcx = 2 := by
    rw [S13,readStep H13.live];exact V13_rcx
  let uses1 := addr (u64At m (a.view+40))
  have ptr13 : s13.regs.get .rdi + addr 40 = addr (a.view+40) := by
    rw [H13.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V14_rdx : s14.regs.get .rdx = uses1 := by
    rw [S13,readStep H13.live,Cpu.setRip_regs,setReg_q_same,ptr13,H13.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 5 < 6))
  have obs13 : accessOf (readWord .rdx .rdi 40 4) s13 = [⟨false,addr (a.view+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr13
  obtain ⟨s15,S14⟩ : ∃ b, b = step (testId .rdx) s14 := ⟨_,rfl⟩
  have H15 : At e s15 56 e.cpu.mem := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live]
    refine H14.same (len := 3) H14.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V15_rax : s15.regs.get .rax = 1 := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live];exact V14_rax
  have V15_r8 : s15.regs.get .r8 = 0 := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live];exact V14_r8
  have V15_r9 : s15.regs.get .r9 = matchId := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live];exact V14_r9
  have V15_rdx : s15.regs.get .rdx = uses1 := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live];exact V14_rdx
  have V15_rcx : s15.regs.get .rcx = 2 := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live];exact V14_rcx
  have C15 : Cc.e.eval s15.flags = decide (uses1 = 0) := by
    rw [S14,show step (testId .rdx) s14 = _ from doTest s14 .rdx H14.live,testFlag,V14_rdx]
  obtain ⟨s16,S15⟩ : ∃ b, b = step (choose .e .rcx .rax) s15 := ⟨_,rfl⟩
  have H16 : At e s16 60 e.cpu.mem := by
    rw [S15,chooseStep _ H15.live]
    refine H15.same (len := 4) H15.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V16_r8 : s16.regs.get .r8 = 0 := by
    rw [S15,chooseStep _ H15.live];exact V15_r8
  have V16_r9 : s16.regs.get .r9 = matchId := by
    rw [S15,chooseStep _ H15.live];exact V15_r9
  let nextIndex : Val := if uses1 = 0 then 1 else 2
  have V16_rcx : s16.regs.get .rcx = nextIndex := by
    rw [S15,chooseStep _ H15.live]
    change (if Cc.e.eval s15.flags then s15.regs.get .rax else s15.regs.get .rcx) = _
    rw [C15,V15_rax,V15_rcx]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,nextIndex]
  obtain ⟨s17,S16⟩ : ∃ b, b = step (readWord .rdx .rdi 32 4) s16 := ⟨_,rfl⟩
  have H17 : At e s17 64 e.cpu.mem := by
    rw [S16,readStep H16.live]
    refine H16.same (len := 4) H16.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  have V17_r8 : s17.regs.get .r8 = 0 := by
    rw [S16,readStep H16.live];exact V16_r8
  have V17_r9 : s17.regs.get .r9 = matchId := by
    rw [S16,readStep H16.live];exact V16_r9
  have V17_rcx : s17.regs.get .rcx = nextIndex := by
    rw [S16,readStep H16.live];exact V16_rcx
  let uses0 := addr (u64At m (a.view+32))
  have ptr16 : s16.regs.get .rdi + addr 32 = addr (a.view+32) := by
    rw [H16.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V17_rdx : s17.regs.get .rdx = uses0 := by
    rw [S16,readStep H16.live,Cpu.setRip_regs,setReg_q_same,ptr16,H16.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 4 < 6))
  have obs16 : accessOf (readWord .rdx .rdi 32 4) s16 = [⟨false,addr (a.view+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr16
  obtain ⟨s18,S17⟩ : ∃ b, b = step (testId .rdx) s17 := ⟨_,rfl⟩
  have H18 : At e s18 67 e.cpu.mem := by
    rw [S17,show step (testId .rdx) s17 = _ from doTest s17 .rdx H17.live]
    refine H17.same (len := 3) H17.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V18_r8 : s18.regs.get .r8 = 0 := by
    rw [S17,show step (testId .rdx) s17 = _ from doTest s17 .rdx H17.live];exact V17_r8
  have V18_r9 : s18.regs.get .r9 = matchId := by
    rw [S17,show step (testId .rdx) s17 = _ from doTest s17 .rdx H17.live];exact V17_r9
  have V18_rdx : s18.regs.get .rdx = uses0 := by
    rw [S17,show step (testId .rdx) s17 = _ from doTest s17 .rdx H17.live];exact V17_rdx
  have V18_rcx : s18.regs.get .rcx = nextIndex := by
    rw [S17,show step (testId .rdx) s17 = _ from doTest s17 .rdx H17.live];exact V17_rcx
  have C18 : Cc.e.eval s18.flags = decide (uses0 = 0) := by
    rw [S17,show step (testId .rdx) s17 = _ from doTest s17 .rdx H17.live,testFlag,V17_rdx]
  obtain ⟨s19,S18⟩ : ∃ b, b = step (choose .e .rcx .r8) s18 := ⟨_,rfl⟩
  have H19 : At e s19 71 e.cpu.mem := by
    rw [S18,chooseStep _ H18.live]
    refine H18.same (len := 4) H18.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V19_r9 : s19.regs.get .r9 = matchId := by
    rw [S18,chooseStep _ H18.live];exact V18_r9
  let index : Val := if uses0 = 0 then 0 else nextIndex
  have V19_rcx : s19.regs.get .rcx = index := by
    rw [S18,chooseStep _ H18.live]
    change (if Cc.e.eval s18.flags then s18.regs.get .r8 else s18.regs.get .rcx) = _
    rw [C18,V18_r8,V18_rcx]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,index]
  have gate : s19.regs.get .r9 = addr (value m a 0) := by
    simp only [value,word,ite_true,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact V19_r9
  have chosen : s19.regs.get .rcx = addr (value m a 1) := by
    simp only [value,word,ite_true,ite_false,show (1 : Nat) ≠ 0 by decide,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact V19_rcx
  refine prepend ha H0 bytes (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr a.view,8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := clear .r8) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := readWord .r9 .rdi 8 4) rfl (by decide) S2
    rfl rfl rfl (items := [⟨false,addr (a.view+8),8⟩]) obs2 ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := testId .rax) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := choose .ne .r9 .r8) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := readWord .rdx .rdi 16 4) rfl (by decide) S5
    rfl rfl rfl (items := [⟨false,addr (a.view+16),8⟩]) obs5 ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := readWord .rcx .rdi 24 4) rfl (by decide) S6
    rfl rfl rfl (items := [⟨false,addr (a.view+24),8⟩]) obs6 ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := testId .rdx) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := choose .ne .rcx .r8) rfl (by decide) S8
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := testId .r9) rfl (by decide) S9
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := choose .e .r9 .rcx) rfl (by decide) S10
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := two) rfl (by decide) S11
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := oneIndex) rfl (by decide) S12
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := readWord .rdx .rdi 40 4) rfl (by decide) S13
    rfl rfl rfl (items := [⟨false,addr (a.view+40),8⟩]) obs13 ?_
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := testId .rdx) rfl (by decide) S14
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H15 (H15.memory.symm ▸ bytes) (op := choose .e .rcx .rax) rfl (by decide) S15
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H16 (H16.memory.symm ▸ bytes) (op := readWord .rdx .rdi 32 4) rfl (by decide) S16
    rfl rfl rfl (items := [⟨false,addr (a.view+32),8⟩]) obs16 ?_
  refine prepend ha H17 (H17.memory.symm ▸ bytes) (op := testId .rdx) rfl (by decide) S17
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H18 (H18.memory.symm ▸ bytes) (op := choose .e .rcx .r8) rfl (by decide) S18
    rfl rfl rfl (items := []) rfl ?_
  have f19 : Filled m a 0 s19.mem.read := by
    rw [H19.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have ptr19 : s19.regs.get .rsi + addr 0 = addr (cell a 0) := by
    rw [H19.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  obtain ⟨s20,S19⟩ : ∃ t, t = step (writeWord .r9 .rsi 0 3) s19 := ⟨_,rfl⟩
  have H20 : At e s20 74 s20.mem := by
    rw [S19,writeStep H19.live]
    refine ⟨H19.live,?_,rfl,H19.regs,H19.direction,H19.fp⟩
    change s19.rip + addr 3 = _
    rw [H19.pc,BitVec.add_assoc];rfl
  have f20 : Filled m a 1 s20.mem.read := by
    rw [S19,writeStep H19.live]
    change Filled _ _ _ (s19.mem.writeSize .q _ _).read
    rw [ptr19,gate]
    have hf := he.wordFit (by decide : 0 < 2)
    exact f19.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s19.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s19.mem _ _ hf)
  have obs19 : accessOf (writeWord .r9 .rsi 0 3) s19 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H19.regs _ (by decide) (by decide) (by decide)).trans output
  have V20_rcx : s20.regs.get .rcx = addr (value m a 1) := by rw [S19,writeStep H19.live];exact chosen
  refine prepend ha H19 (H19.memory.symm ▸ bytes) (op := writeWord .r9 .rsi 0 3) rfl (by decide) S19
    rfl rfl rfl (items := [⟨true,addr a.out,8⟩]) obs19 ?_
  have ptr20 : s20.regs.get .rsi + addr 8 = addr (cell a 1) := by
    rw [H20.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  obtain ⟨s21,S20⟩ : ∃ t, t = step (writeWord .rcx .rsi 8 4) s20 := ⟨_,rfl⟩
  have H21 : At e s21 78 s21.mem := by
    rw [S20,writeStep H20.live]
    refine ⟨H20.live,?_,rfl,H20.regs,H20.direction,H20.fp⟩
    change s20.rip + addr 4 = _
    rw [H20.pc,BitVec.add_assoc];rfl
  have f21 : Filled m a 2 s21.mem.read := by
    rw [S20,writeStep H20.live]
    change Filled _ _ _ (s20.mem.writeSize .q _ _).read
    rw [ptr20,V20_rcx]
    have hf := he.wordFit (by decide : 1 < 2)
    exact f20.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s20.mem _ (addr (value m a 1)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 1))⟩
      (writeSize_q_unchanged s20.mem _ _ hf)
  have obs20 : accessOf (writeWord .rcx .rsi 8 4) s20 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr20
  refine prepend ha H20 (loaded ha f20.frame) (op := writeWord .rcx .rsi 8 4) rfl (by decide) S20
    rfl rfl rfl (items := [⟨true,addr (a.out+8),8⟩]) obs20 ?_
  obtain ⟨s22,S21⟩ : ∃ b, b = step zeroStatus s21 := ⟨_,rfl⟩
  obtain ⟨H22,v22⟩ := zeroed H21 S21
  exact prepend ha H21 (loaded ha f21.frame) (op := zeroStatus) rfl (by decide) S21
    rfl rfl rfl (items := []) rfl (done ha 80 rfl (by decide) s22 H22 0 v22 ⟨f21.finish he,f21.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 8) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 16) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 24) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 40) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 32) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 0) (len := 8) (w := true) (he.outFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 8) (len := 8) (w := true) (he.outFit) (by decide) hp)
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
            steps := Nat.le_refl 23 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeGossipState.ControlTrace (machine) controlExecution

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
      · change ¬Within 0x20038 48 p; unfold Within; omega
      · change ¬(Within 0x30000 16 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 16 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_gossip_state
