import LanternReference.NodeDbEnvelopePut
import LanternModels.X86_64.lantern_node_db_envelope_putImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_db_envelope_put

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelopePut Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args)   := 31

abbrev imageBytes := lantern_node_db_envelope_put.bytes0
private abbrev bodyLen := 142

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev full : Instr := ⟨.mov .d (.reg .r8) (.imm 6),6⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩


def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 224 7, [0x48, 0x8b, 0x87, 0xe0, 0x00, 0x00, 0x00]),
   (7, full, [0x41, 0xb8, 0x06, 0x00, 0x00, 0x00]),
   (13, ⟨.bin .xor .q (.reg .rax) (.reg .r8),3⟩, [0x4c, 0x31, 0xc0]),
   (16, readWord .rcx .rdi 176 7, [0x48, 0x8b, 0x8f, 0xb0, 0x00, 0x00, 0x00]),
   (23, readWord .r9 .rsi 144 7, [0x4c, 0x8b, 0x8e, 0x90, 0x00, 0x00, 0x00]),
   (30, ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩, [0x4c, 0x31, 0xc9]),
   (33, ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩, [0x48, 0x09, 0xc8]),
   (36, readWord .rcx .rdi 184 7, [0x48, 0x8b, 0x8f, 0xb8, 0x00, 0x00, 0x00]),
   (43, readWord .r9 .rsi 152 7, [0x4c, 0x8b, 0x8e, 0x98, 0x00, 0x00, 0x00]),
   (50, ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩, [0x4c, 0x31, 0xc9]),
   (53, ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩, [0x48, 0x09, 0xc8]),
   (56, readWord .rcx .rdi 192 7, [0x48, 0x8b, 0x8f, 0xc0, 0x00, 0x00, 0x00]),
   (63, readWord .r9 .rsi 160 7, [0x4c, 0x8b, 0x8e, 0xa0, 0x00, 0x00, 0x00]),
   (70, ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩, [0x4c, 0x31, 0xc9]),
   (73, ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩, [0x48, 0x09, 0xc8]),
   (76, readWord .rcx .rdi 200 7, [0x48, 0x8b, 0x8f, 0xc8, 0x00, 0x00, 0x00]),
   (83, readWord .r9 .rsi 168 7, [0x4c, 0x8b, 0x8e, 0xa8, 0x00, 0x00, 0x00]),
   (90, ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩, [0x4c, 0x31, 0xc9]),
   (93, ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩, [0x48, 0x09, 0xc8]),
   (96, clear .r9, [0x45, 0x31, 0xc9]),
   (99, ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩, [0x48, 0x85, 0xc0]),
   (102, choose .ne .r8 .r9, [0x4d, 0x0f, 0x45, 0xc1]),
   (106, readWord .rax .rdi 216 7, [0x48, 0x8b, 0x87, 0xd8, 0x00, 0x00, 0x00]),
   (113, readWord .rcx .rdi 232 7, [0x48, 0x8b, 0x8f, 0xe8, 0x00, 0x00, 0x00]),
   (120, readWord .r9 .rdi 64 4, [0x4c, 0x8b, 0x4f, 0x40]),
   (124, writeWord .r8 .rdx 0 3, [0x4c, 0x89, 0x02]),
   (127, writeWord .rax .rdx 8 4, [0x48, 0x89, 0x42, 0x08]),
   (131, writeWord .rcx .rdx 16 4, [0x48, 0x89, 0x4a, 0x10]),
   (135, writeWord .r9 .rdx 24 4, [0x4c, 0x89, 0x4a, 0x18]),
   (139, zeroStatus, [0x31, 0xc0]),
   (141, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9) → t.regs.get g = s.regs.get g)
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
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9) := by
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



private theorem fullStep (s : Cpu) (h : Live s) :
    step full s = next (put s .r8 6) 6 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl


private def tested (s : Cpu) (r : GPR) : Cpu :=
  next {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem doTest (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.bin .test .q (.reg r) (.reg r),3⟩ s = tested s r := by
  rw [step_test_reg_reg _ _ _ h]
  simp [tested, getReg_q, trunc_q, BitVec.and_self]


private theorem xorStep (s : Cpu) (h : Live s) (d b : GPR) :
    step ⟨.bin .xor .q (.reg d) (.reg b),3⟩ s =
      ((s.undefBit.snd.setFlags
        (Flags.logic .q (s.regs.get d ^^^ s.regs.get b) (s.oracle.bits s.oracle.cursor) s.flags)).setReg
          .q d (s.regs.get d ^^^ s.regs.get b)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q] <;> rfl

private theorem orStep (s : Cpu) (h : Live s) (d b : GPR) :
    step ⟨.bin .or .q (.reg d) (.reg b),3⟩ s =
      ((s.undefBit.snd.setFlags
        (Flags.logic .q (s.regs.get d ||| s.regs.get b) (s.oracle.bits s.oracle.cursor) s.flags)).setReg
          .q d (s.regs.get d ||| s.regs.get b)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q] <;> rfl

private theorem chooseStep (s : Cpu) (h : Live s) (cc : Cc) (d x : GPR) :
    step (choose cc d x) s = next (put s d
       (if cc.eval s.flags then s.regs.get x else s.regs.get d)) 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,choose,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q,Cpu.setReg,Value.writeView,trunc_q]
  <;> rfl

variable {e : Env} {m : Memory} {a : Args}

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)


private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+224),8⟩,
   ⟨false,addr (a.view+176),8⟩,
   ⟨false,addr (a.child+144),8⟩,
   ⟨false,addr (a.view+184),8⟩,
   ⟨false,addr (a.child+152),8⟩,
   ⟨false,addr (a.view+192),8⟩,
   ⟨false,addr (a.child+160),8⟩,
   ⟨false,addr (a.view+200),8⟩,
   ⟨false,addr (a.child+168),8⟩,
   ⟨false,addr (a.view+216),8⟩,
   ⟨false,addr (a.view+232),8⟩,
   ⟨false,addr (a.view+64),8⟩,
   ⟨true,addr (a.out+0),8⟩,
   ⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,
   ⟨true,addr (a.out+24),8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])



  have childPtr : e.cpu.regs.get .rsi = addr a.child := ha.2.argValues 1 (by simp [argsList])
  have outputPtr : e.cpu.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 224 7) s0 := ⟨_,rfl⟩
  have H1 : At e s1 7 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 7) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr0 : s0.regs.get .rdi + addr 224 = addr (a.view+224) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V1_rax : s1.regs.get .rax = word m (a.view+224) := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs0 : accessOf (readWord .rax .rdi 224 7) s0 = [⟨false,addr (a.view+224),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr0
  obtain ⟨s2,S1⟩ : ∃ b, b = step (full) s1 := ⟨_,rfl⟩
  have H2 : At e s2 13 e.cpu.mem := by
    rw [S1,fullStep _ H1.live]
    refine H1.same (len := 6) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V2_r8 : s2.regs.get .r8 = (6 : Val) := by rw [S1,fullStep _ H1.live];rfl
  have V2_rax : s2.regs.get .rax = word m (a.view+224) := by rw [S1,fullStep _ H1.live];exact V1_rax
  obtain ⟨s3,S2⟩ : ∃ b, b = step (⟨.bin .xor .q (.reg .rax) (.reg .r8),3⟩) s2 := ⟨_,rfl⟩
  have H3 : At e s3 16 e.cpu.mem := by
    rw [S2,xorStep _ H2.live]
    refine H2.same (len := 3) H2.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  let diff3 := word m (a.view+224) ^^^ (6 : Val)
  have V3_rax : s3.regs.get .rax = diff3 := by
    rw [S2,xorStep _ H2.live,Cpu.setRip_regs,setReg_q_same,V2_rax,V2_r8]
  have V3_r8 : s3.regs.get .r8 = (6 : Val) := by rw [S2,xorStep _ H2.live];exact V2_r8
  obtain ⟨s4,S3⟩ : ∃ b, b = step (readWord .rcx .rdi 176 7) s3 := ⟨_,rfl⟩
  have H4 : At e s4 23 e.cpu.mem := by
    rw [S3,readStep H3.live]
    refine H3.same (len := 7) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr3 : s3.regs.get .rdi + addr 176 = addr (a.view+176) := by
    rw [H3.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V4_rcx : s4.regs.get .rcx = word m (a.view+176) := by
    rw [S3,readStep H3.live,Cpu.setRip_regs,setReg_q_same,ptr3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs3 : accessOf (readWord .rcx .rdi 176 7) s3 = [⟨false,addr (a.view+176),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr3
  have V4_rax : s4.regs.get .rax = diff3 := by rw [S3,readStep H3.live];exact V3_rax
  have V4_r8 : s4.regs.get .r8 = (6 : Val) := by rw [S3,readStep H3.live];exact V3_r8
  obtain ⟨s5,S4⟩ : ∃ b, b = step (readWord .r9 .rsi 144 7) s4 := ⟨_,rfl⟩
  have H5 : At e s5 30 e.cpu.mem := by
    rw [S4,readStep H4.live]
    refine H4.same (len := 7) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have ptr4 : s4.regs.get .rsi + addr 144 = addr (a.child+144) := by
    rw [H4.regs _ (by decide) (by decide) (by decide),childPtr,← BitVec.ofNat_add]
  have V5_r9 : s5.regs.get .r9 = word m (a.child+144) := by
    rw [S4,readStep H4.live,Cpu.setRip_regs,setReg_q_same,ptr4,H4.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.childFit (by decide))
  have obs4 : accessOf (readWord .r9 .rsi 144 7) s4 = [⟨false,addr (a.child+144),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr4
  have V5_rax : s5.regs.get .rax = diff3 := by rw [S4,readStep H4.live];exact V4_rax
  have V5_r8 : s5.regs.get .r8 = (6 : Val) := by rw [S4,readStep H4.live];exact V4_r8
  have V5_rcx : s5.regs.get .rcx = word m (a.view+176) := by rw [S4,readStep H4.live];exact V4_rcx
  obtain ⟨s6,S5⟩ : ∃ b, b = step (⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) s5 := ⟨_,rfl⟩
  have H6 : At e s6 33 e.cpu.mem := by
    rw [S5,xorStep _ H5.live]
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  let diff6 := word m (a.view+176) ^^^ word m (a.child+144)
  have V6_rcx : s6.regs.get .rcx = diff6 := by
    rw [S5,xorStep _ H5.live,Cpu.setRip_regs,setReg_q_same,V5_rcx,V5_r9]
  have V6_rax : s6.regs.get .rax = diff3 := by rw [S5,xorStep _ H5.live];exact V5_rax
  have V6_r8 : s6.regs.get .r8 = (6 : Val) := by rw [S5,xorStep _ H5.live];exact V5_r8
  have V6_r9 : s6.regs.get .r9 = word m (a.child+144) := by rw [S5,xorStep _ H5.live];exact V5_r9
  obtain ⟨s7,S6⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) s6 := ⟨_,rfl⟩
  have H7 : At e s7 36 e.cpu.mem := by
    rw [S6,orStep _ H6.live]
    refine H6.same (len := 3) H6.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  let diff7 := diff3 ||| diff6
  have V7_rax : s7.regs.get .rax = diff7 := by
    rw [S6,orStep _ H6.live,Cpu.setRip_regs,setReg_q_same,V6_rax,V6_rcx]
  have V7_r8 : s7.regs.get .r8 = (6 : Val) := by rw [S6,orStep _ H6.live];exact V6_r8
  have V7_rcx : s7.regs.get .rcx = diff6 := by rw [S6,orStep _ H6.live];exact V6_rcx
  have V7_r9 : s7.regs.get .r9 = word m (a.child+144) := by rw [S6,orStep _ H6.live];exact V6_r9
  obtain ⟨s8,S7⟩ : ∃ b, b = step (readWord .rcx .rdi 184 7) s7 := ⟨_,rfl⟩
  have H8 : At e s8 43 e.cpu.mem := by
    rw [S7,readStep H7.live]
    refine H7.same (len := 7) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr7 : s7.regs.get .rdi + addr 184 = addr (a.view+184) := by
    rw [H7.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V8_rcx : s8.regs.get .rcx = word m (a.view+184) := by
    rw [S7,readStep H7.live,Cpu.setRip_regs,setReg_q_same,ptr7,H7.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs7 : accessOf (readWord .rcx .rdi 184 7) s7 = [⟨false,addr (a.view+184),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr7
  have V8_rax : s8.regs.get .rax = diff7 := by rw [S7,readStep H7.live];exact V7_rax
  have V8_r8 : s8.regs.get .r8 = (6 : Val) := by rw [S7,readStep H7.live];exact V7_r8
  have V8_r9 : s8.regs.get .r9 = word m (a.child+144) := by rw [S7,readStep H7.live];exact V7_r9
  obtain ⟨s9,S8⟩ : ∃ b, b = step (readWord .r9 .rsi 152 7) s8 := ⟨_,rfl⟩
  have H9 : At e s9 50 e.cpu.mem := by
    rw [S8,readStep H8.live]
    refine H8.same (len := 7) H8.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have ptr8 : s8.regs.get .rsi + addr 152 = addr (a.child+152) := by
    rw [H8.regs _ (by decide) (by decide) (by decide),childPtr,← BitVec.ofNat_add]
  have V9_r9 : s9.regs.get .r9 = word m (a.child+152) := by
    rw [S8,readStep H8.live,Cpu.setRip_regs,setReg_q_same,ptr8,H8.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.childFit (by decide))
  have obs8 : accessOf (readWord .r9 .rsi 152 7) s8 = [⟨false,addr (a.child+152),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr8
  have V9_rax : s9.regs.get .rax = diff7 := by rw [S8,readStep H8.live];exact V8_rax
  have V9_r8 : s9.regs.get .r8 = (6 : Val) := by rw [S8,readStep H8.live];exact V8_r8
  have V9_rcx : s9.regs.get .rcx = word m (a.view+184) := by rw [S8,readStep H8.live];exact V8_rcx
  obtain ⟨s10,S9⟩ : ∃ b, b = step (⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) s9 := ⟨_,rfl⟩
  have H10 : At e s10 53 e.cpu.mem := by
    rw [S9,xorStep _ H9.live]
    refine H9.same (len := 3) H9.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  let diff10 := word m (a.view+184) ^^^ word m (a.child+152)
  have V10_rcx : s10.regs.get .rcx = diff10 := by
    rw [S9,xorStep _ H9.live,Cpu.setRip_regs,setReg_q_same,V9_rcx,V9_r9]
  have V10_rax : s10.regs.get .rax = diff7 := by rw [S9,xorStep _ H9.live];exact V9_rax
  have V10_r8 : s10.regs.get .r8 = (6 : Val) := by rw [S9,xorStep _ H9.live];exact V9_r8
  have V10_r9 : s10.regs.get .r9 = word m (a.child+152) := by rw [S9,xorStep _ H9.live];exact V9_r9
  obtain ⟨s11,S10⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) s10 := ⟨_,rfl⟩
  have H11 : At e s11 56 e.cpu.mem := by
    rw [S10,orStep _ H10.live]
    refine H10.same (len := 3) H10.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  let diff11 := diff7 ||| diff10
  have V11_rax : s11.regs.get .rax = diff11 := by
    rw [S10,orStep _ H10.live,Cpu.setRip_regs,setReg_q_same,V10_rax,V10_rcx]
  have V11_r8 : s11.regs.get .r8 = (6 : Val) := by rw [S10,orStep _ H10.live];exact V10_r8
  have V11_rcx : s11.regs.get .rcx = diff10 := by rw [S10,orStep _ H10.live];exact V10_rcx
  have V11_r9 : s11.regs.get .r9 = word m (a.child+152) := by rw [S10,orStep _ H10.live];exact V10_r9
  obtain ⟨s12,S11⟩ : ∃ b, b = step (readWord .rcx .rdi 192 7) s11 := ⟨_,rfl⟩
  have H12 : At e s12 63 e.cpu.mem := by
    rw [S11,readStep H11.live]
    refine H11.same (len := 7) H11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr11 : s11.regs.get .rdi + addr 192 = addr (a.view+192) := by
    rw [H11.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V12_rcx : s12.regs.get .rcx = word m (a.view+192) := by
    rw [S11,readStep H11.live,Cpu.setRip_regs,setReg_q_same,ptr11,H11.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs11 : accessOf (readWord .rcx .rdi 192 7) s11 = [⟨false,addr (a.view+192),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr11
  have V12_rax : s12.regs.get .rax = diff11 := by rw [S11,readStep H11.live];exact V11_rax
  have V12_r8 : s12.regs.get .r8 = (6 : Val) := by rw [S11,readStep H11.live];exact V11_r8
  have V12_r9 : s12.regs.get .r9 = word m (a.child+152) := by rw [S11,readStep H11.live];exact V11_r9
  obtain ⟨s13,S12⟩ : ∃ b, b = step (readWord .r9 .rsi 160 7) s12 := ⟨_,rfl⟩
  have H13 : At e s13 70 e.cpu.mem := by
    rw [S12,readStep H12.live]
    refine H12.same (len := 7) H12.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have ptr12 : s12.regs.get .rsi + addr 160 = addr (a.child+160) := by
    rw [H12.regs _ (by decide) (by decide) (by decide),childPtr,← BitVec.ofNat_add]
  have V13_r9 : s13.regs.get .r9 = word m (a.child+160) := by
    rw [S12,readStep H12.live,Cpu.setRip_regs,setReg_q_same,ptr12,H12.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.childFit (by decide))
  have obs12 : accessOf (readWord .r9 .rsi 160 7) s12 = [⟨false,addr (a.child+160),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr12
  have V13_rax : s13.regs.get .rax = diff11 := by rw [S12,readStep H12.live];exact V12_rax
  have V13_r8 : s13.regs.get .r8 = (6 : Val) := by rw [S12,readStep H12.live];exact V12_r8
  have V13_rcx : s13.regs.get .rcx = word m (a.view+192) := by rw [S12,readStep H12.live];exact V12_rcx
  obtain ⟨s14,S13⟩ : ∃ b, b = step (⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) s13 := ⟨_,rfl⟩
  have H14 : At e s14 73 e.cpu.mem := by
    rw [S13,xorStep _ H13.live]
    refine H13.same (len := 3) H13.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  let diff14 := word m (a.view+192) ^^^ word m (a.child+160)
  have V14_rcx : s14.regs.get .rcx = diff14 := by
    rw [S13,xorStep _ H13.live,Cpu.setRip_regs,setReg_q_same,V13_rcx,V13_r9]
  have V14_rax : s14.regs.get .rax = diff11 := by rw [S13,xorStep _ H13.live];exact V13_rax
  have V14_r8 : s14.regs.get .r8 = (6 : Val) := by rw [S13,xorStep _ H13.live];exact V13_r8
  have V14_r9 : s14.regs.get .r9 = word m (a.child+160) := by rw [S13,xorStep _ H13.live];exact V13_r9
  obtain ⟨s15,S14⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) s14 := ⟨_,rfl⟩
  have H15 : At e s15 76 e.cpu.mem := by
    rw [S14,orStep _ H14.live]
    refine H14.same (len := 3) H14.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  let diff15 := diff11 ||| diff14
  have V15_rax : s15.regs.get .rax = diff15 := by
    rw [S14,orStep _ H14.live,Cpu.setRip_regs,setReg_q_same,V14_rax,V14_rcx]
  have V15_r8 : s15.regs.get .r8 = (6 : Val) := by rw [S14,orStep _ H14.live];exact V14_r8
  have V15_rcx : s15.regs.get .rcx = diff14 := by rw [S14,orStep _ H14.live];exact V14_rcx
  have V15_r9 : s15.regs.get .r9 = word m (a.child+160) := by rw [S14,orStep _ H14.live];exact V14_r9
  obtain ⟨s16,S15⟩ : ∃ b, b = step (readWord .rcx .rdi 200 7) s15 := ⟨_,rfl⟩
  have H16 : At e s16 83 e.cpu.mem := by
    rw [S15,readStep H15.live]
    refine H15.same (len := 7) H15.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr15 : s15.regs.get .rdi + addr 200 = addr (a.view+200) := by
    rw [H15.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V16_rcx : s16.regs.get .rcx = word m (a.view+200) := by
    rw [S15,readStep H15.live,Cpu.setRip_regs,setReg_q_same,ptr15,H15.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs15 : accessOf (readWord .rcx .rdi 200 7) s15 = [⟨false,addr (a.view+200),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr15
  have V16_rax : s16.regs.get .rax = diff15 := by rw [S15,readStep H15.live];exact V15_rax
  have V16_r8 : s16.regs.get .r8 = (6 : Val) := by rw [S15,readStep H15.live];exact V15_r8
  have V16_r9 : s16.regs.get .r9 = word m (a.child+160) := by rw [S15,readStep H15.live];exact V15_r9
  obtain ⟨s17,S16⟩ : ∃ b, b = step (readWord .r9 .rsi 168 7) s16 := ⟨_,rfl⟩
  have H17 : At e s17 90 e.cpu.mem := by
    rw [S16,readStep H16.live]
    refine H16.same (len := 7) H16.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have ptr16 : s16.regs.get .rsi + addr 168 = addr (a.child+168) := by
    rw [H16.regs _ (by decide) (by decide) (by decide),childPtr,← BitVec.ofNat_add]
  have V17_r9 : s17.regs.get .r9 = word m (a.child+168) := by
    rw [S16,readStep H16.live,Cpu.setRip_regs,setReg_q_same,ptr16,H16.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.childFit (by decide))
  have obs16 : accessOf (readWord .r9 .rsi 168 7) s16 = [⟨false,addr (a.child+168),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr16
  have V17_rax : s17.regs.get .rax = diff15 := by rw [S16,readStep H16.live];exact V16_rax
  have V17_r8 : s17.regs.get .r8 = (6 : Val) := by rw [S16,readStep H16.live];exact V16_r8
  have V17_rcx : s17.regs.get .rcx = word m (a.view+200) := by rw [S16,readStep H16.live];exact V16_rcx
  obtain ⟨s18,S17⟩ : ∃ b, b = step (⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) s17 := ⟨_,rfl⟩
  have H18 : At e s18 93 e.cpu.mem := by
    rw [S17,xorStep _ H17.live]
    refine H17.same (len := 3) H17.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  let diff18 := word m (a.view+200) ^^^ word m (a.child+168)
  have V18_rcx : s18.regs.get .rcx = diff18 := by
    rw [S17,xorStep _ H17.live,Cpu.setRip_regs,setReg_q_same,V17_rcx,V17_r9]
  have V18_rax : s18.regs.get .rax = diff15 := by rw [S17,xorStep _ H17.live];exact V17_rax
  have V18_r8 : s18.regs.get .r8 = (6 : Val) := by rw [S17,xorStep _ H17.live];exact V17_r8
  have V18_r9 : s18.regs.get .r9 = word m (a.child+168) := by rw [S17,xorStep _ H17.live];exact V17_r9
  obtain ⟨s19,S18⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) s18 := ⟨_,rfl⟩
  have H19 : At e s19 96 e.cpu.mem := by
    rw [S18,orStep _ H18.live]
    refine H18.same (len := 3) H18.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  let diff19 := diff15 ||| diff18
  have V19_rax : s19.regs.get .rax = diff19 := by
    rw [S18,orStep _ H18.live,Cpu.setRip_regs,setReg_q_same,V18_rax,V18_rcx]
  have V19_r8 : s19.regs.get .r8 = (6 : Val) := by rw [S18,orStep _ H18.live];exact V18_r8
  have V19_rcx : s19.regs.get .rcx = diff18 := by rw [S18,orStep _ H18.live];exact V18_rcx
  have V19_r9 : s19.regs.get .r9 = word m (a.child+168) := by rw [S18,orStep _ H18.live];exact V18_r9
  obtain ⟨s20,S19⟩ : ∃ b, b = step (clear .r9) s19 := ⟨_,rfl⟩
  have H20 : At e s20 99 e.cpu.mem := by
    rw [S19,clearStep _ _ H19.live]
    refine H19.same (len := 3) H19.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have V20_r9 : s20.regs.get .r9 = (0 : Val) := by rw [S19,clearStep _ _ H19.live];rfl
  have V20_rax : s20.regs.get .rax = diff19 := by rw [S19,clearStep _ _ H19.live];exact V19_rax
  have V20_r8 : s20.regs.get .r8 = (6 : Val) := by rw [S19,clearStep _ _ H19.live];exact V19_r8
  have V20_rcx : s20.regs.get .rcx = diff18 := by rw [S19,clearStep _ _ H19.live];exact V19_rcx
  obtain ⟨s21,S20⟩ : ∃ b, b = step (⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩) s20 := ⟨_,rfl⟩
  have H21 : At e s21 102 e.cpu.mem := by
    rw [S20,doTest _ _ H20.live]
    refine H20.same (len := 3) H20.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V21_rax : s21.regs.get .rax = diff19 := by rw [S20,doTest _ _ H20.live];exact V20_rax
  have V21_r8 : s21.regs.get .r8 = (6 : Val) := by rw [S20,doTest _ _ H20.live];exact V20_r8
  have V21_rcx : s21.regs.get .rcx = diff18 := by rw [S20,doTest _ _ H20.live];exact V20_rcx
  have V21_r9 : s21.regs.get .r9 = (0 : Val) := by rw [S20,doTest _ _ H20.live];exact V20_r9
  obtain ⟨s22,S21⟩ : ∃ b, b = step (choose .ne .r8 .r9) s21 := ⟨_,rfl⟩
  have H22 : At e s22 106 e.cpu.mem := by
    rw [S21,chooseStep _ H21.live]
    refine H21.same (len := 4) H21.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V22_r8 : s22.regs.get .r8 = output m a 0 := by
    rw [S21,chooseStep _ H21.live,V21_r9,V21_r8,S20,doTest _ _ H20.live]
    simp only [tested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,V20_rax]
    change (if (! (mismatch m a == 0#64)) then (0 : Val) else 6) = _
    by_cases h : mismatch m a = 0#64 <;> simp [output,h,show (0 : Val) = 0#64 from rfl]
  have V22_rax : s22.regs.get .rax = diff19 := by rw [S21,chooseStep _ H21.live];exact V21_rax
  have V22_rcx : s22.regs.get .rcx = diff18 := by rw [S21,chooseStep _ H21.live];exact V21_rcx
  have V22_r9 : s22.regs.get .r9 = (0 : Val) := by rw [S21,chooseStep _ H21.live];exact V21_r9
  obtain ⟨s23,S22⟩ : ∃ b, b = step (readWord .rax .rdi 216 7) s22 := ⟨_,rfl⟩
  have H23 : At e s23 113 e.cpu.mem := by
    rw [S22,readStep H22.live]
    refine H22.same (len := 7) H22.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr22 : s22.regs.get .rdi + addr 216 = addr (a.view+216) := by
    rw [H22.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V23_rax : s23.regs.get .rax = word m (a.view+216) := by
    rw [S22,readStep H22.live,Cpu.setRip_regs,setReg_q_same,ptr22,H22.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs22 : accessOf (readWord .rax .rdi 216 7) s22 = [⟨false,addr (a.view+216),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr22
  have V23_r8 : s23.regs.get .r8 = output m a 0 := by rw [S22,readStep H22.live];exact V22_r8
  have V23_rcx : s23.regs.get .rcx = diff18 := by rw [S22,readStep H22.live];exact V22_rcx
  have V23_r9 : s23.regs.get .r9 = (0 : Val) := by rw [S22,readStep H22.live];exact V22_r9
  obtain ⟨s24,S23⟩ : ∃ b, b = step (readWord .rcx .rdi 232 7) s23 := ⟨_,rfl⟩
  have H24 : At e s24 120 e.cpu.mem := by
    rw [S23,readStep H23.live]
    refine H23.same (len := 7) H23.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr23 : s23.regs.get .rdi + addr 232 = addr (a.view+232) := by
    rw [H23.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V24_rcx : s24.regs.get .rcx = word m (a.view+232) := by
    rw [S23,readStep H23.live,Cpu.setRip_regs,setReg_q_same,ptr23,H23.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs23 : accessOf (readWord .rcx .rdi 232 7) s23 = [⟨false,addr (a.view+232),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr23
  have V24_rax : s24.regs.get .rax = word m (a.view+216) := by rw [S23,readStep H23.live];exact V23_rax
  have V24_r8 : s24.regs.get .r8 = output m a 0 := by rw [S23,readStep H23.live];exact V23_r8
  have V24_r9 : s24.regs.get .r9 = (0 : Val) := by rw [S23,readStep H23.live];exact V23_r9
  obtain ⟨s25,S24⟩ : ∃ b, b = step (readWord .r9 .rdi 64 4) s24 := ⟨_,rfl⟩
  have H25 : At e s25 124 e.cpu.mem := by
    rw [S24,readStep H24.live]
    refine H24.same (len := 4) H24.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have ptr24 : s24.regs.get .rdi + addr 64 = addr (a.view+64) := by
    rw [H24.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V25_r9 : s25.regs.get .r9 = word m (a.view+64) := by
    rw [S24,readStep H24.live,Cpu.setRip_regs,setReg_q_same,ptr24,H24.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fieldFit he.viewFit (by decide))
  have obs24 : accessOf (readWord .r9 .rdi 64 4) s24 = [⟨false,addr (a.view+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr24
  have V25_rax : s25.regs.get .rax = word m (a.view+216) := by rw [S24,readStep H24.live];exact V24_rax
  have V25_r8 : s25.regs.get .r8 = output m a 0 := by rw [S24,readStep H24.live];exact V24_r8
  have V25_rcx : s25.regs.get .rcx = word m (a.view+232) := by rw [S24,readStep H24.live];exact V24_rcx
  refine prepend ha H0 bytes (op := readWord .rax .rdi 224 7) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr (a.view+224),8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := full) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := ⟨.bin .xor .q (.reg .rax) (.reg .r8),3⟩) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := readWord .rcx .rdi 176 7) rfl (by decide) S3
    rfl rfl rfl (items := [⟨false,addr (a.view+176),8⟩]) obs3 ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := readWord .r9 .rsi 144 7) rfl (by decide) S4
    rfl rfl rfl (items := [⟨false,addr (a.child+144),8⟩]) obs4 ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := readWord .rcx .rdi 184 7) rfl (by decide) S7
    rfl rfl rfl (items := [⟨false,addr (a.view+184),8⟩]) obs7 ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := readWord .r9 .rsi 152 7) rfl (by decide) S8
    rfl rfl rfl (items := [⟨false,addr (a.child+152),8⟩]) obs8 ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) rfl (by decide) S9
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) rfl (by decide) S10
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := readWord .rcx .rdi 192 7) rfl (by decide) S11
    rfl rfl rfl (items := [⟨false,addr (a.view+192),8⟩]) obs11 ?_
  refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := readWord .r9 .rsi 160 7) rfl (by decide) S12
    rfl rfl rfl (items := [⟨false,addr (a.child+160),8⟩]) obs12 ?_
  refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) rfl (by decide) S13
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) rfl (by decide) S14
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H15 (H15.memory.symm ▸ bytes) (op := readWord .rcx .rdi 200 7) rfl (by decide) S15
    rfl rfl rfl (items := [⟨false,addr (a.view+200),8⟩]) obs15 ?_
  refine prepend ha H16 (H16.memory.symm ▸ bytes) (op := readWord .r9 .rsi 168 7) rfl (by decide) S16
    rfl rfl rfl (items := [⟨false,addr (a.child+168),8⟩]) obs16 ?_
  refine prepend ha H17 (H17.memory.symm ▸ bytes) (op := ⟨.bin .xor .q (.reg .rcx) (.reg .r9),3⟩) rfl (by decide) S17
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H18 (H18.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩) rfl (by decide) S18
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H19 (H19.memory.symm ▸ bytes) (op := clear .r9) rfl (by decide) S19
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H20 (H20.memory.symm ▸ bytes) (op := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩) rfl (by decide) S20
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H21 (H21.memory.symm ▸ bytes) (op := choose .ne .r8 .r9) rfl (by decide) S21
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H22 (H22.memory.symm ▸ bytes) (op := readWord .rax .rdi 216 7) rfl (by decide) S22
    rfl rfl rfl (items := [⟨false,addr (a.view+216),8⟩]) obs22 ?_
  refine prepend ha H23 (H23.memory.symm ▸ bytes) (op := readWord .rcx .rdi 232 7) rfl (by decide) S23
    rfl rfl rfl (items := [⟨false,addr (a.view+232),8⟩]) obs23 ?_
  refine prepend ha H24 (H24.memory.symm ▸ bytes) (op := readWord .r9 .rdi 64 4) rfl (by decide) S24
    rfl rfl rfl (items := [⟨false,addr (a.view+64),8⟩]) obs24 ?_
  have f25 : Filled m a 0 s25.mem.read := by
    rw [H25.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have ptr25 : s25.regs.get .rdx + addr 0 = addr (a.out+0) := by
    rw [H25.regs _ (by decide) (by decide) (by decide),outputPtr,← BitVec.ofNat_add]
  obtain ⟨s26,S25⟩ : ∃ t, t = step (writeWord .r8 .rdx 0 3) s25 := ⟨_,rfl⟩
  have H26 : At e s26 127 s26.mem := by
    rw [S25,writeStep H25.live]
    refine ⟨H25.live,?_,rfl,H25.regs,H25.direction,H25.fp⟩
    change s25.rip + addr 3 = _
    rw [H25.pc,BitVec.add_assoc];rfl
  have val25 : s25.regs.get .r8 = output m a 0 := by
    exact V25_r8
  have f26 : Filled m a 1 s26.mem.read := by
    rw [S25,writeStep H25.live,ptr25,val25]
    have hf := he.wordFit (by decide : 0 < 4)
    exact f25.next he (by decide)
      ⟨valueLt m a _,readLE_write8 s25.mem _ (output m a 0) hf⟩
      (writeSize_q_unchanged s25.mem _ _ hf)
  have obs25 : accessOf (writeWord .r8 .rdx 0 3) s25 = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H25.regs _ (by decide) (by decide) (by decide)).trans outputPtr
  refine prepend ha H25 (H25.memory.symm ▸ bytes) (op := writeWord .r8 .rdx 0 3) rfl (by decide) S25
    rfl rfl rfl (items := [⟨true,addr (a.out+0),8⟩]) obs25 ?_
  have ptr26 : s26.regs.get .rdx + addr 8 = addr (a.out+8) := by
    rw [H26.regs _ (by decide) (by decide) (by decide),outputPtr,← BitVec.ofNat_add]
  obtain ⟨s27,S26⟩ : ∃ t, t = step (writeWord .rax .rdx 8 4) s26 := ⟨_,rfl⟩
  have H27 : At e s27 131 s27.mem := by
    rw [S26,writeStep H26.live]
    refine ⟨H26.live,?_,rfl,H26.regs,H26.direction,H26.fp⟩
    change s26.rip + addr 4 = _
    rw [H26.pc,BitVec.add_assoc];rfl
  have val26 : s26.regs.get .rax = output m a 1 := by
    rw [S25,writeStep H25.live,Cpu.setRip_regs]; change s25.regs.get .rax = _
    exact V25_rax
  have f27 : Filled m a 2 s27.mem.read := by
    rw [S26,writeStep H26.live,ptr26,val26]
    have hf := he.wordFit (by decide : 1 < 4)
    exact f26.next he (by decide)
      ⟨valueLt m a _,readLE_write8 s26.mem _ (output m a 1) hf⟩
      (writeSize_q_unchanged s26.mem _ _ hf)
  have obs26 : accessOf (writeWord .rax .rdx 8 4) s26 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr26
  refine prepend ha H26 (loaded ha f26.frame) (op := writeWord .rax .rdx 8 4) rfl (by decide) S26
    rfl rfl rfl (items := [⟨true,addr (a.out+8),8⟩]) obs26 ?_
  have ptr27 : s27.regs.get .rdx + addr 16 = addr (a.out+16) := by
    rw [H27.regs _ (by decide) (by decide) (by decide),outputPtr,← BitVec.ofNat_add]
  obtain ⟨s28,S27⟩ : ∃ t, t = step (writeWord .rcx .rdx 16 4) s27 := ⟨_,rfl⟩
  have H28 : At e s28 135 s28.mem := by
    rw [S27,writeStep H27.live]
    refine ⟨H27.live,?_,rfl,H27.regs,H27.direction,H27.fp⟩
    change s27.rip + addr 4 = _
    rw [H27.pc,BitVec.add_assoc];rfl
  have val27 : s27.regs.get .rcx = output m a 2 := by
    rw [S26,writeStep H26.live,Cpu.setRip_regs]; change s26.regs.get .rcx = _
    rw [S25,writeStep H25.live,Cpu.setRip_regs]; change s25.regs.get .rcx = _
    exact V25_rcx
  have f28 : Filled m a 3 s28.mem.read := by
    rw [S27,writeStep H27.live,ptr27,val27]
    have hf := he.wordFit (by decide : 2 < 4)
    exact f27.next he (by decide)
      ⟨valueLt m a _,readLE_write8 s27.mem _ (output m a 2) hf⟩
      (writeSize_q_unchanged s27.mem _ _ hf)
  have obs27 : accessOf (writeWord .rcx .rdx 16 4) s27 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr27
  refine prepend ha H27 (loaded ha f27.frame) (op := writeWord .rcx .rdx 16 4) rfl (by decide) S27
    rfl rfl rfl (items := [⟨true,addr (a.out+16),8⟩]) obs27 ?_
  have ptr28 : s28.regs.get .rdx + addr 24 = addr (a.out+24) := by
    rw [H28.regs _ (by decide) (by decide) (by decide),outputPtr,← BitVec.ofNat_add]
  obtain ⟨s29,S28⟩ : ∃ t, t = step (writeWord .r9 .rdx 24 4) s28 := ⟨_,rfl⟩
  have H29 : At e s29 139 s29.mem := by
    rw [S28,writeStep H28.live]
    refine ⟨H28.live,?_,rfl,H28.regs,H28.direction,H28.fp⟩
    change s28.rip + addr 4 = _
    rw [H28.pc,BitVec.add_assoc];rfl
  have val28 : s28.regs.get .r9 = output m a 3 := by
    rw [S27,writeStep H27.live,Cpu.setRip_regs]; change s27.regs.get .r9 = _
    rw [S26,writeStep H26.live,Cpu.setRip_regs]; change s26.regs.get .r9 = _
    rw [S25,writeStep H25.live,Cpu.setRip_regs]; change s25.regs.get .r9 = _
    exact V25_r9
  have f29 : Filled m a 4 s29.mem.read := by
    rw [S28,writeStep H28.live,ptr28,val28]
    have hf := he.wordFit (by decide : 3 < 4)
    exact f28.next he (by decide)
      ⟨valueLt m a _,readLE_write8 s28.mem _ (output m a 3) hf⟩
      (writeSize_q_unchanged s28.mem _ _ hf)
  have obs28 : accessOf (writeWord .r9 .rdx 24 4) s28 = [⟨true,addr (a.out+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr28
  refine prepend ha H28 (loaded ha f28.frame) (op := writeWord .r9 .rdx 24 4) rfl (by decide) S28
    rfl rfl rfl (items := [⟨true,addr (a.out+24),8⟩]) obs28 ?_
  obtain ⟨s30,S29⟩ : ∃ t, t = step zeroStatus s29 := ⟨_,rfl⟩
  obtain ⟨H30,v30⟩ := zeroed H29 S29
  exact prepend ha H29 (loaded ha f29.frame) (op := zeroStatus) rfl (by decide) S29
    rfl rfl rfl (items := []) rfl (done ha 141 rfl (by decide) s30 H30 0 v30 ⟨f29.finish he,f29.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact Or.inl (accessInside (off := 224) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 176) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 144) (len := 8) (w := false) he.childFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 184) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 152) (len := 8) (w := false) he.childFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 192) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 160) (len := 8) (w := false) he.childFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 200) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 168) (len := 8) (w := false) he.childFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 216) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 232) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 64) (len := 8) (w := false) he.viewFit (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 8) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 16) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 24) (len := 8) (w := true) he.outFit (by decide) hp)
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
            steps := Nat.le_refl 31 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeDbEnvelopePut.ControlTrace (machine) controlExecution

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
  let args : Args := ⟨0x20038, 0x21000, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.view)).set .rsi (addr args.child)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬(Within 0x20038 248 p ∨ Within 0x21000 248 p); unfold Within; omega
      · change ¬(Within 0x30000 32 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 32 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_db_envelope_put
