import LanternReference.NodeArchiveQueue
import LanternModels.X86_64.lantern_node_archive_queueImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_archive_queue

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeArchiveQueue Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 32

abbrev imageBytes := lantern_node_archive_queue.bytes0
private abbrev bodyLen := 119

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev cmpSlot : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private abbrev full : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
private abbrev diff : Instr := ⟨.mov .d (.reg .rcx) (.imm 5),5⟩
private def shift : Instr := Lantern.Proofs.X86_64.lantern_app_fork.shift .rax 13
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, readWord .r9 .rdi 8 4, [0x4c, 0x8b, 0x4f, 0x08]),
   (7, readWord .rcx .rdi 16 4, [0x48, 0x8b, 0x4f, 0x10]),
   (11, readWord .r8 .rdi 24 4, [0x4c, 0x8b, 0x47, 0x18]),
   (15, writeWord .r9 .rsi 0 3, [0x4c, 0x89, 0x0e]),
   (18, clear .r9, [0x45, 0x31, 0xc9]),
   (21, shift, [0x48, 0xc1, 0xe8, 0x0d]),
   (25, cmpSlot, [0x48, 0x39, 0xc8]),
   (28, choose .ne .r8 .r9, [0x4d, 0x0f, 0x45, 0xc1]),
   (32, writeWord .rax .rsi 8 4, [0x48, 0x89, 0x46, 0x08]),
   (36, writeWord .r8 .rsi 16 4, [0x4c, 0x89, 0x46, 0x10]),
   (40, full, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (45, diff, [0xb9, 0x05, 0x00, 0x00, 0x00]),
   (50, ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩, [0x4d, 0x85, 0xc0]),
   (53, choose .ne .rax .rcx, [0x48, 0x0f, 0x45, 0xc1]),
   (57, writeWord .rax .rsi 24 4, [0x48, 0x89, 0x46, 0x18]),
   (61, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (64, writeWord .rax .rsi 32 4, [0x48, 0x89, 0x46, 0x20]),
   (68, writeWord .r9 .rsi 40 4, [0x4c, 0x89, 0x4e, 0x28]),
   (72, readWord .rax .rdi 32 4, [0x48, 0x8b, 0x47, 0x20]),
   (76, writeWord .rax .rsi 48 4, [0x48, 0x89, 0x46, 0x30]),
   (80, readWord .rax .rdi 40 4, [0x48, 0x8b, 0x47, 0x28]),
   (84, writeWord .rax .rsi 56 4, [0x48, 0x89, 0x46, 0x38]),
   (88, readWord .rax .rdi 48 4, [0x48, 0x8b, 0x47, 0x30]),
   (92, writeWord .rax .rsi 64 4, [0x48, 0x89, 0x46, 0x40]),
   (96, readWord .rax .rdi 56 4, [0x48, 0x8b, 0x47, 0x38]),
   (100, writeWord .rax .rsi 72 4, [0x48, 0x89, 0x46, 0x48]),
   (104, writeWord .r9 .rsi 80 4, [0x4c, 0x89, 0x4e, 0x50]),
   (108, writeWord .r9 .rsi 88 4, [0x4c, 0x89, 0x4e, 0x58]),
   (112, writeWord .r9 .rsi 96 4, [0x4c, 0x89, 0x4e, 0x60]),
   (116, zeroStatus, [0x31, 0xc0]),
   (118, returnInstr, [0xc3])]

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


private theorem shiftStep (s : Cpu) (h : s.ms = none) :
    let t := X86.step shift s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get .rax = s.regs.get .rax >>> 13 ∧
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) := by
  have live : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rax 13#8 (len := 4) live (by decide)
  change X86.step shift s = _ at hs
  rw [hs]
  simp only [show Flags.shiftCount .q 13#8 = 13 from rfl, trunc_q, getReg_q]
  refine ⟨h, trivial, trivial, rfl, ?_, ?_⟩
  · simp [Value.writeView, trunc_q, Regs.get_set_same]
  · intro g hg
    exact setReg_q_ne _ _ _ _ hg

private theorem shiftFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step shift s) = floatingState s := by
  have hlive : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rax 13#8 (len := 4) hlive (by decide)
  change X86.step shift s = _ at hs
  rw [hs]
  rfl

private theorem cmpStep (s : Cpu) (h : Live s) :
    step cmpSlot s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,
    Flags.subResult] <;> rfl

private def tested (s : Cpu) (r : GPR) : Cpu :=
  next {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem doTest (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.bin .test .q (.reg r) (.reg r),3⟩ s = tested s r := by
  rw [step_test_reg_reg _ _ _ h]
  simp [tested, getReg_q, trunc_q, BitVec.and_self]


private theorem fullStep (s : Cpu) (h : Live s) :
    step full s = next (put s .rax 4) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem diffStep (s : Cpu) (h : Live s) :
    step diff s = next (put s .rcx 5) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem different (x y : Val) (flags : Flags) :
    Cc.eval .ne (Flags.sub .q x y flags) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
  bv_omega

private theorem chooseStep (s : Cpu) (h : Live s) (cc : Cc) (d x : GPR) :
    step (choose cc d x) s = next (put s d
       (if cc.eval s.flags then s.regs.get x else s.regs.get d)) 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,choose,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q,Cpu.setReg,Value.writeView,trunc_q]
  <;> rfl

variable {e : Env} {m : Memory} {a : Args}

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+0),8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+24),8⟩,
   ⟨true,addr (a.out+0),8⟩,
   ⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,
   ⟨true,addr (a.out+24),8⟩,
   ⟨false,addr (a.view+0),8⟩,
   ⟨true,addr (a.out+32),8⟩,
   ⟨true,addr (a.out+40),8⟩,
   ⟨false,addr (a.view+32),8⟩,
   ⟨true,addr (a.out+48),8⟩,
   ⟨false,addr (a.view+40),8⟩,
   ⟨true,addr (a.out+56),8⟩,
   ⟨false,addr (a.view+48),8⟩,
   ⟨true,addr (a.out+64),8⟩,
   ⟨false,addr (a.view+56),8⟩,
   ⟨true,addr (a.out+72),8⟩,
   ⟨true,addr (a.out+80),8⟩,
   ⟨true,addr (a.out+88),8⟩,
   ⟨true,addr (a.out+96),8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])


  have output : e.cpu.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  have f0 : Filled m a 0 s0.mem.read := by
    rw [H0.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr (a.view+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H0.regs _ (by decide) (by decide) (by decide)).trans input
  have H1 : At e s1 3 s1.mem := by
    rw [S0,readStep H0.live]
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 3 = _
      rw [H0.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H0.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f1 : Filled m a 0 s1.mem.read := by rw [S0,readStep H0.live];exact f0
  have V1_rax : s1.regs.get .rax = word m a 0 := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0]
    rw [readSize_q_eq_ofNat_u64At _ s0.mem.read _ (fun _ => rfl) (he.input (by decide : 0 < 8)),
      f0.input he (by decide : 0 < 8)] <;> rfl
  obtain ⟨s2,S1⟩ : ∃ b, b = step (readWord .r9 .rdi 8 4) s1 := ⟨_,rfl⟩
  have ptr1 : s1.regs.get .rdi + addr 8 = addr (a.view+8) := by
    rw [H1.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs1 : accessOf (readWord .r9 .rdi 8 4) s1 = [⟨false,addr (a.view+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr1
  have H2 : At e s2 7 s2.mem := by
    rw [S1,readStep H1.live]
    refine ⟨H1.live,?_,rfl,?_,H1.direction,H1.fp⟩
    · change s1.rip + addr 4 = _
      rw [H1.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H1.regs g x y z)
      cases g <;> first | exact (z.2 rfl).elim | rfl
  have f2 : Filled m a 0 s2.mem.read := by rw [S1,readStep H1.live];exact f1
  have V2_r9 : s2.regs.get .r9 = word m a 1 := by
    rw [S1,readStep H1.live,Cpu.setRip_regs,setReg_q_same,ptr1]
    rw [readSize_q_eq_ofNat_u64At _ s1.mem.read _ (fun _ => rfl) (he.input (by decide : 1 < 8)),
      f1.input he (by decide : 1 < 8)] <;> rfl
  have V2_rax : s2.regs.get .rax = word m a 0 := by rw [S1,readStep H1.live];exact V1_rax
  obtain ⟨s3,S2⟩ : ∃ b, b = step (readWord .rcx .rdi 16 4) s2 := ⟨_,rfl⟩
  have ptr2 : s2.regs.get .rdi + addr 16 = addr (a.view+16) := by
    rw [H2.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs2 : accessOf (readWord .rcx .rdi 16 4) s2 = [⟨false,addr (a.view+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr2
  have H3 : At e s3 11 s3.mem := by
    rw [S2,readStep H2.live]
    refine ⟨H2.live,?_,rfl,?_,H2.direction,H2.fp⟩
    · change s2.rip + addr 4 = _
      rw [H2.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H2.regs g x y z)
      cases g <;> first | exact (y rfl).elim | rfl
  have f3 : Filled m a 0 s3.mem.read := by rw [S2,readStep H2.live];exact f2
  have V3_rcx : s3.regs.get .rcx = word m a 2 := by
    rw [S2,readStep H2.live,Cpu.setRip_regs,setReg_q_same,ptr2]
    rw [readSize_q_eq_ofNat_u64At _ s2.mem.read _ (fun _ => rfl) (he.input (by decide : 2 < 8)),
      f2.input he (by decide : 2 < 8)] <;> rfl
  have V3_rax : s3.regs.get .rax = word m a 0 := by rw [S2,readStep H2.live];exact V2_rax
  have V3_r9 : s3.regs.get .r9 = word m a 1 := by rw [S2,readStep H2.live];exact V2_r9
  obtain ⟨s4,S3⟩ : ∃ b, b = step (readWord .r8 .rdi 24 4) s3 := ⟨_,rfl⟩
  have ptr3 : s3.regs.get .rdi + addr 24 = addr (a.view+24) := by
    rw [H3.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs3 : accessOf (readWord .r8 .rdi 24 4) s3 = [⟨false,addr (a.view+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr3
  have H4 : At e s4 15 s4.mem := by
    rw [S3,readStep H3.live]
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 4 = _
      rw [H3.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H3.regs g x y z)
      cases g <;> first | exact (z.1 rfl).elim | rfl
  have f4 : Filled m a 0 s4.mem.read := by rw [S3,readStep H3.live];exact f3
  have V4_r8 : s4.regs.get .r8 = word m a 3 := by
    rw [S3,readStep H3.live,Cpu.setRip_regs,setReg_q_same,ptr3]
    rw [readSize_q_eq_ofNat_u64At _ s3.mem.read _ (fun _ => rfl) (he.input (by decide : 3 < 8)),
      f3.input he (by decide : 3 < 8)] <;> rfl
  have V4_rax : s4.regs.get .rax = word m a 0 := by rw [S3,readStep H3.live];exact V3_rax
  have V4_r9 : s4.regs.get .r9 = word m a 1 := by rw [S3,readStep H3.live];exact V3_r9
  have V4_rcx : s4.regs.get .rcx = word m a 2 := by rw [S3,readStep H3.live];exact V3_rcx
  obtain ⟨s5,S4⟩ : ∃ b, b = step (writeWord .r9 .rsi 0 3) s4 := ⟨_,rfl⟩
  have ptr4 : s4.regs.get .rsi + addr 0 = addr (a.out+0) := by
    rw [H4.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs4 : accessOf (writeWord .r9 .rsi 0 3) s4 = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H4.regs _ (by decide) (by decide) (by decide)).trans output
  have H5 : At e s5 18 s5.mem := by
    rw [S4,writeStep H4.live]
    refine ⟨H4.live,?_,rfl,?_,H4.direction,H4.fp⟩
    · change s4.rip + addr 3 = _
      rw [H4.pc,BitVec.add_assoc];rfl
    · exact H4.regs
  have W4 : s4.regs.get .r9 = addr (value m a 0) := by
    rw [V4_r9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f5 : Filled m a 1 s5.mem.read := by
    rw [S4,writeStep H4.live]
    change Filled _ _ _ (s4.mem.writeSize .q _ _).read
    rw [ptr4,W4]
    have hf := he.wordFit (by decide : 0 < 13)
    exact f4.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s4.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s4.mem _ _ hf)
  have V5_rax : s5.regs.get .rax = word m a 0 := by rw [S4,writeStep H4.live];exact V4_rax
  have V5_r9 : s5.regs.get .r9 = word m a 1 := by rw [S4,writeStep H4.live];exact V4_r9
  have V5_rcx : s5.regs.get .rcx = word m a 2 := by rw [S4,writeStep H4.live];exact V4_rcx
  have V5_r8 : s5.regs.get .r8 = word m a 3 := by rw [S4,writeStep H4.live];exact V4_r8
  obtain ⟨s6,S5⟩ : ∃ b, b = step (clear .r9) s5 := ⟨_,rfl⟩
  have H6 : At e s6 21 s6.mem := by
    rw [S5,clearStep _ _ H5.live]
    refine ⟨H5.live,?_,rfl,?_,H5.direction,H5.fp⟩
    · change s5.rip + addr 3 = _
      rw [H5.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H5.regs g x y z)
      cases g <;> first | exact (z.2 rfl).elim | rfl
  have f6 : Filled m a 1 s6.mem.read := by rw [S5,clearStep _ _ H5.live];exact f5
  have V6_r9 : s6.regs.get .r9 = 0 := by
    rw [S5,clearStep _ _ H5.live];rfl
  have V6_rax : s6.regs.get .rax = word m a 0 := by rw [S5,clearStep _ _ H5.live];exact V5_rax
  have V6_rcx : s6.regs.get .rcx = word m a 2 := by rw [S5,clearStep _ _ H5.live];exact V5_rcx
  have V6_r8 : s6.regs.get .r8 = word m a 3 := by rw [S5,clearStep _ _ H5.live];exact V5_r8
  obtain ⟨s7,S6⟩ : ∃ b, b = step (shift) s6 := ⟨_,rfl⟩
  obtain ⟨live,mm,pc,df,word6,keep⟩ := shiftStep s6 H6.live
  have H7 : At e s7 25 s7.mem := by
    rw [S6]
    refine ⟨live,?_,rfl,fun g x y z => (keep g x).trans (H6.regs g x y z),df.trans H6.direction,(shiftFP H6.live).trans H6.fp⟩
    rw [pc,H6.pc,BitVec.add_assoc];rfl
  have f7 : Filled m a 1 s7.mem.read := by rw [S6,mm];exact f6
  have V7_rax : s7.regs.get .rax = segment m a := by rw [S6,word6,V6_rax];rfl
  have V7_r9 : s7.regs.get .r9 = 0 := by rw [S6,keep _ (by decide)];exact V6_r9
  have V7_rcx : s7.regs.get .rcx = word m a 2 := by rw [S6,keep _ (by decide)];exact V6_rcx
  have V7_r8 : s7.regs.get .r8 = word m a 3 := by rw [S6,keep _ (by decide)];exact V6_r8
  obtain ⟨s8,S7⟩ : ∃ b, b = step (cmpSlot) s7 := ⟨_,rfl⟩
  have H8 : At e s8 28 s8.mem := by
    rw [S7,cmpStep _ H7.live]
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 3 = _
      rw [H7.pc,BitVec.add_assoc];rfl
    · exact H7.regs
  have f8 : Filled m a 1 s8.mem.read := by rw [S7,cmpStep _ H7.live];exact f7
  have V8_rax : s8.regs.get .rax = segment m a := by rw [S7,cmpStep _ H7.live];exact V7_rax
  have V8_r9 : s8.regs.get .r9 = 0 := by rw [S7,cmpStep _ H7.live];exact V7_r9
  have V8_rcx : s8.regs.get .rcx = word m a 2 := by rw [S7,cmpStep _ H7.live];exact V7_rcx
  have V8_r8 : s8.regs.get .r8 = word m a 3 := by rw [S7,cmpStep _ H7.live];exact V7_r8
  obtain ⟨s9,S8⟩ : ∃ b, b = step (choose .ne .r8 .r9) s8 := ⟨_,rfl⟩
  have H9 : At e s9 32 s9.mem := by
    rw [S8,chooseStep _ H8.live]
    refine ⟨H8.live,?_,rfl,?_,H8.direction,H8.fp⟩
    · change s8.rip + addr 4 = _
      rw [H8.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H8.regs g x y z)
      cases g <;> first | exact (z.1 rfl).elim | rfl
  have f9 : Filled m a 1 s9.mem.read := by rw [S8,chooseStep _ H8.live];exact f8
  have V9_r8 : s9.regs.get .r8 = offset m a := by
    rw [S8,chooseStep _ H8.live,V8_r9,V8_r8,S7,cmpStep _ H7.live]
    change (if Cc.eval .ne (Flags.sub .q (s7.regs.get .rax) (s7.regs.get .rcx) s7.flags) then (0 : Val) else word m a 3) = _
    rw [different,V7_rax,V7_rcx]
    by_cases h : segment m a = word m a 2 <;> simp [offset,h]
  have V9_rax : s9.regs.get .rax = segment m a := by rw [S8,chooseStep _ H8.live];exact V8_rax
  have V9_r9 : s9.regs.get .r9 = 0 := by rw [S8,chooseStep _ H8.live];exact V8_r9
  obtain ⟨s10,S9⟩ : ∃ b, b = step (writeWord .rax .rsi 8 4) s9 := ⟨_,rfl⟩
  have ptr9 : s9.regs.get .rsi + addr 8 = addr (a.out+8) := by
    rw [H9.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs9 : accessOf (writeWord .rax .rsi 8 4) s9 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr9
  have H10 : At e s10 36 s10.mem := by
    rw [S9,writeStep H9.live]
    refine ⟨H9.live,?_,rfl,?_,H9.direction,H9.fp⟩
    · change s9.rip + addr 4 = _
      rw [H9.pc,BitVec.add_assoc];rfl
    · exact H9.regs
  have W9 : s9.regs.get .rax = addr (value m a 1) := by
    rw [V9_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f10 : Filled m a 2 s10.mem.read := by
    rw [S9,writeStep H9.live]
    change Filled _ _ _ (s9.mem.writeSize .q _ _).read
    rw [ptr9,W9]
    have hf := he.wordFit (by decide : 1 < 13)
    exact f9.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s9.mem _ (addr (value m a 1)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 1))⟩
      (writeSize_q_unchanged s9.mem _ _ hf)
  have V10_rax : s10.regs.get .rax = segment m a := by rw [S9,writeStep H9.live];exact V9_rax
  have V10_r9 : s10.regs.get .r9 = 0 := by rw [S9,writeStep H9.live];exact V9_r9
  have V10_r8 : s10.regs.get .r8 = offset m a := by rw [S9,writeStep H9.live];exact V9_r8
  obtain ⟨s11,S10⟩ : ∃ b, b = step (writeWord .r8 .rsi 16 4) s10 := ⟨_,rfl⟩
  have ptr10 : s10.regs.get .rsi + addr 16 = addr (a.out+16) := by
    rw [H10.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs10 : accessOf (writeWord .r8 .rsi 16 4) s10 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr10
  have H11 : At e s11 40 s11.mem := by
    rw [S10,writeStep H10.live]
    refine ⟨H10.live,?_,rfl,?_,H10.direction,H10.fp⟩
    · change s10.rip + addr 4 = _
      rw [H10.pc,BitVec.add_assoc];rfl
    · exact H10.regs
  have W10 : s10.regs.get .r8 = addr (value m a 2) := by
    rw [V10_r8]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f11 : Filled m a 3 s11.mem.read := by
    rw [S10,writeStep H10.live]
    change Filled _ _ _ (s10.mem.writeSize .q _ _).read
    rw [ptr10,W10]
    have hf := he.wordFit (by decide : 2 < 13)
    exact f10.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s10.mem _ (addr (value m a 2)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 2))⟩
      (writeSize_q_unchanged s10.mem _ _ hf)
  have V11_rax : s11.regs.get .rax = segment m a := by rw [S10,writeStep H10.live];exact V10_rax
  have V11_r9 : s11.regs.get .r9 = 0 := by rw [S10,writeStep H10.live];exact V10_r9
  have V11_r8 : s11.regs.get .r8 = offset m a := by rw [S10,writeStep H10.live];exact V10_r8
  obtain ⟨s12,S11⟩ : ∃ b, b = step (full) s11 := ⟨_,rfl⟩
  have H12 : At e s12 45 s12.mem := by
    rw [S11,fullStep _ H11.live]
    refine ⟨H11.live,?_,rfl,?_,H11.direction,H11.fp⟩
    · change s11.rip + addr 5 = _
      rw [H11.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H11.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f12 : Filled m a 3 s12.mem.read := by rw [S11,fullStep _ H11.live];exact f11
  have V12_rax : s12.regs.get .rax = 4 := by
    rw [S11,fullStep _ H11.live];rfl
  have V12_r9 : s12.regs.get .r9 = 0 := by rw [S11,fullStep _ H11.live];exact V11_r9
  have V12_r8 : s12.regs.get .r8 = offset m a := by rw [S11,fullStep _ H11.live];exact V11_r8
  obtain ⟨s13,S12⟩ : ∃ b, b = step (diff) s12 := ⟨_,rfl⟩
  have H13 : At e s13 50 s13.mem := by
    rw [S12,diffStep _ H12.live]
    refine ⟨H12.live,?_,rfl,?_,H12.direction,H12.fp⟩
    · change s12.rip + addr 5 = _
      rw [H12.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H12.regs g x y z)
      cases g <;> first | exact (y rfl).elim | rfl
  have f13 : Filled m a 3 s13.mem.read := by rw [S12,diffStep _ H12.live];exact f12
  have V13_rcx : s13.regs.get .rcx = 5 := by
    rw [S12,diffStep _ H12.live];rfl
  have V13_rax : s13.regs.get .rax = 4 := by rw [S12,diffStep _ H12.live];exact V12_rax
  have V13_r9 : s13.regs.get .r9 = 0 := by rw [S12,diffStep _ H12.live];exact V12_r9
  have V13_r8 : s13.regs.get .r8 = offset m a := by rw [S12,diffStep _ H12.live];exact V12_r8
  obtain ⟨s14,S13⟩ : ∃ b, b = step (⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩) s13 := ⟨_,rfl⟩
  have H14 : At e s14 53 s14.mem := by
    rw [S13,doTest _ _ H13.live]
    refine ⟨H13.live,?_,rfl,?_,H13.direction,H13.fp⟩
    · change s13.rip + addr 3 = _
      rw [H13.pc,BitVec.add_assoc];rfl
    · exact H13.regs
  have f14 : Filled m a 3 s14.mem.read := by rw [S13,doTest _ _ H13.live];exact f13
  have V14_rax : s14.regs.get .rax = 4 := by rw [S13,doTest _ _ H13.live];exact V13_rax
  have V14_r9 : s14.regs.get .r9 = 0 := by rw [S13,doTest _ _ H13.live];exact V13_r9
  have V14_r8 : s14.regs.get .r8 = offset m a := by rw [S13,doTest _ _ H13.live];exact V13_r8
  have V14_rcx : s14.regs.get .rcx = 5 := by rw [S13,doTest _ _ H13.live];exact V13_rcx
  obtain ⟨s15,S14⟩ : ∃ b, b = step (choose .ne .rax .rcx) s14 := ⟨_,rfl⟩
  have H15 : At e s15 57 s15.mem := by
    rw [S14,chooseStep _ H14.live]
    refine ⟨H14.live,?_,rfl,?_,H14.direction,H14.fp⟩
    · change s14.rip + addr 4 = _
      rw [H14.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H14.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f15 : Filled m a 3 s15.mem.read := by rw [S14,chooseStep _ H14.live];exact f14
  have V15_rax : s15.regs.get .rax = transition m a 3 := by
    rw [S14,chooseStep _ H14.live,V14_rcx,V14_rax,S13,doTest _ _ H13.live]
    simp only [tested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,V13_r8]
    change (if (! (offset m a == 0#64)) then (5 : Val) else 4) = _
    by_cases h : offset m a = 0#64 <;> simp [transition,h,show (0 : Val) = 0#64 from rfl]
  have V15_r9 : s15.regs.get .r9 = 0 := by rw [S14,chooseStep _ H14.live];exact V14_r9
  obtain ⟨s16,S15⟩ : ∃ b, b = step (writeWord .rax .rsi 24 4) s15 := ⟨_,rfl⟩
  have ptr15 : s15.regs.get .rsi + addr 24 = addr (a.out+24) := by
    rw [H15.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs15 : accessOf (writeWord .rax .rsi 24 4) s15 = [⟨true,addr (a.out+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr15
  have H16 : At e s16 61 s16.mem := by
    rw [S15,writeStep H15.live]
    refine ⟨H15.live,?_,rfl,?_,H15.direction,H15.fp⟩
    · change s15.rip + addr 4 = _
      rw [H15.pc,BitVec.add_assoc];rfl
    · exact H15.regs
  have W15 : s15.regs.get .rax = addr (value m a 3) := by
    rw [V15_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f16 : Filled m a 4 s16.mem.read := by
    rw [S15,writeStep H15.live]
    change Filled _ _ _ (s15.mem.writeSize .q _ _).read
    rw [ptr15,W15]
    have hf := he.wordFit (by decide : 3 < 13)
    exact f15.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s15.mem _ (addr (value m a 3)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 3))⟩
      (writeSize_q_unchanged s15.mem _ _ hf)
  have V16_rax : s16.regs.get .rax = transition m a 3 := by rw [S15,writeStep H15.live];exact V15_rax
  have V16_r9 : s16.regs.get .r9 = 0 := by rw [S15,writeStep H15.live];exact V15_r9
  obtain ⟨s17,S16⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s16 := ⟨_,rfl⟩
  have ptr16 : s16.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H16.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs16 : accessOf (readWord .rax .rdi 0 3) s16 = [⟨false,addr (a.view+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H16.regs _ (by decide) (by decide) (by decide)).trans input
  have H17 : At e s17 64 s17.mem := by
    rw [S16,readStep H16.live]
    refine ⟨H16.live,?_,rfl,?_,H16.direction,H16.fp⟩
    · change s16.rip + addr 3 = _
      rw [H16.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H16.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f17 : Filled m a 4 s17.mem.read := by rw [S16,readStep H16.live];exact f16
  have V17_rax : s17.regs.get .rax = word m a 0 := by
    rw [S16,readStep H16.live,Cpu.setRip_regs,setReg_q_same,ptr16]
    rw [readSize_q_eq_ofNat_u64At _ s16.mem.read _ (fun _ => rfl) (he.input (by decide : 0 < 8)),
      f16.input he (by decide : 0 < 8)] <;> rfl
  have V17_r9 : s17.regs.get .r9 = 0 := by rw [S16,readStep H16.live];exact V16_r9
  obtain ⟨s18,S17⟩ : ∃ b, b = step (writeWord .rax .rsi 32 4) s17 := ⟨_,rfl⟩
  have ptr17 : s17.regs.get .rsi + addr 32 = addr (a.out+32) := by
    rw [H17.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs17 : accessOf (writeWord .rax .rsi 32 4) s17 = [⟨true,addr (a.out+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr17
  have H18 : At e s18 68 s18.mem := by
    rw [S17,writeStep H17.live]
    refine ⟨H17.live,?_,rfl,?_,H17.direction,H17.fp⟩
    · change s17.rip + addr 4 = _
      rw [H17.pc,BitVec.add_assoc];rfl
    · exact H17.regs
  have W17 : s17.regs.get .rax = addr (value m a 4) := by
    rw [V17_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f18 : Filled m a 5 s18.mem.read := by
    rw [S17,writeStep H17.live]
    change Filled _ _ _ (s17.mem.writeSize .q _ _).read
    rw [ptr17,W17]
    have hf := he.wordFit (by decide : 4 < 13)
    exact f17.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s17.mem _ (addr (value m a 4)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 4))⟩
      (writeSize_q_unchanged s17.mem _ _ hf)
  have V18_rax : s18.regs.get .rax = word m a 0 := by rw [S17,writeStep H17.live];exact V17_rax
  have V18_r9 : s18.regs.get .r9 = 0 := by rw [S17,writeStep H17.live];exact V17_r9
  obtain ⟨s19,S18⟩ : ∃ b, b = step (writeWord .r9 .rsi 40 4) s18 := ⟨_,rfl⟩
  have ptr18 : s18.regs.get .rsi + addr 40 = addr (a.out+40) := by
    rw [H18.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs18 : accessOf (writeWord .r9 .rsi 40 4) s18 = [⟨true,addr (a.out+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr18
  have H19 : At e s19 72 s19.mem := by
    rw [S18,writeStep H18.live]
    refine ⟨H18.live,?_,rfl,?_,H18.direction,H18.fp⟩
    · change s18.rip + addr 4 = _
      rw [H18.pc,BitVec.add_assoc];rfl
    · exact H18.regs
  have W18 : s18.regs.get .r9 = addr (value m a 5) := by
    rw [V18_r9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f19 : Filled m a 6 s19.mem.read := by
    rw [S18,writeStep H18.live]
    change Filled _ _ _ (s18.mem.writeSize .q _ _).read
    rw [ptr18,W18]
    have hf := he.wordFit (by decide : 5 < 13)
    exact f18.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s18.mem _ (addr (value m a 5)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 5))⟩
      (writeSize_q_unchanged s18.mem _ _ hf)
  have V19_rax : s19.regs.get .rax = word m a 0 := by rw [S18,writeStep H18.live];exact V18_rax
  have V19_r9 : s19.regs.get .r9 = 0 := by rw [S18,writeStep H18.live];exact V18_r9
  obtain ⟨s20,S19⟩ : ∃ b, b = step (readWord .rax .rdi 32 4) s19 := ⟨_,rfl⟩
  have ptr19 : s19.regs.get .rdi + addr 32 = addr (a.view+32) := by
    rw [H19.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs19 : accessOf (readWord .rax .rdi 32 4) s19 = [⟨false,addr (a.view+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr19
  have H20 : At e s20 76 s20.mem := by
    rw [S19,readStep H19.live]
    refine ⟨H19.live,?_,rfl,?_,H19.direction,H19.fp⟩
    · change s19.rip + addr 4 = _
      rw [H19.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H19.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f20 : Filled m a 6 s20.mem.read := by rw [S19,readStep H19.live];exact f19
  have V20_rax : s20.regs.get .rax = word m a 4 := by
    rw [S19,readStep H19.live,Cpu.setRip_regs,setReg_q_same,ptr19]
    rw [readSize_q_eq_ofNat_u64At _ s19.mem.read _ (fun _ => rfl) (he.input (by decide : 4 < 8)),
      f19.input he (by decide : 4 < 8)] <;> rfl
  have V20_r9 : s20.regs.get .r9 = 0 := by rw [S19,readStep H19.live];exact V19_r9
  obtain ⟨s21,S20⟩ : ∃ b, b = step (writeWord .rax .rsi 48 4) s20 := ⟨_,rfl⟩
  have ptr20 : s20.regs.get .rsi + addr 48 = addr (a.out+48) := by
    rw [H20.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs20 : accessOf (writeWord .rax .rsi 48 4) s20 = [⟨true,addr (a.out+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr20
  have H21 : At e s21 80 s21.mem := by
    rw [S20,writeStep H20.live]
    refine ⟨H20.live,?_,rfl,?_,H20.direction,H20.fp⟩
    · change s20.rip + addr 4 = _
      rw [H20.pc,BitVec.add_assoc];rfl
    · exact H20.regs
  have W20 : s20.regs.get .rax = addr (value m a 6) := by
    rw [V20_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f21 : Filled m a 7 s21.mem.read := by
    rw [S20,writeStep H20.live]
    change Filled _ _ _ (s20.mem.writeSize .q _ _).read
    rw [ptr20,W20]
    have hf := he.wordFit (by decide : 6 < 13)
    exact f20.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s20.mem _ (addr (value m a 6)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 6))⟩
      (writeSize_q_unchanged s20.mem _ _ hf)
  have V21_rax : s21.regs.get .rax = word m a 4 := by rw [S20,writeStep H20.live];exact V20_rax
  have V21_r9 : s21.regs.get .r9 = 0 := by rw [S20,writeStep H20.live];exact V20_r9
  obtain ⟨s22,S21⟩ : ∃ b, b = step (readWord .rax .rdi 40 4) s21 := ⟨_,rfl⟩
  have ptr21 : s21.regs.get .rdi + addr 40 = addr (a.view+40) := by
    rw [H21.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs21 : accessOf (readWord .rax .rdi 40 4) s21 = [⟨false,addr (a.view+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr21
  have H22 : At e s22 84 s22.mem := by
    rw [S21,readStep H21.live]
    refine ⟨H21.live,?_,rfl,?_,H21.direction,H21.fp⟩
    · change s21.rip + addr 4 = _
      rw [H21.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H21.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f22 : Filled m a 7 s22.mem.read := by rw [S21,readStep H21.live];exact f21
  have V22_rax : s22.regs.get .rax = word m a 5 := by
    rw [S21,readStep H21.live,Cpu.setRip_regs,setReg_q_same,ptr21]
    rw [readSize_q_eq_ofNat_u64At _ s21.mem.read _ (fun _ => rfl) (he.input (by decide : 5 < 8)),
      f21.input he (by decide : 5 < 8)] <;> rfl
  have V22_r9 : s22.regs.get .r9 = 0 := by rw [S21,readStep H21.live];exact V21_r9
  obtain ⟨s23,S22⟩ : ∃ b, b = step (writeWord .rax .rsi 56 4) s22 := ⟨_,rfl⟩
  have ptr22 : s22.regs.get .rsi + addr 56 = addr (a.out+56) := by
    rw [H22.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs22 : accessOf (writeWord .rax .rsi 56 4) s22 = [⟨true,addr (a.out+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr22
  have H23 : At e s23 88 s23.mem := by
    rw [S22,writeStep H22.live]
    refine ⟨H22.live,?_,rfl,?_,H22.direction,H22.fp⟩
    · change s22.rip + addr 4 = _
      rw [H22.pc,BitVec.add_assoc];rfl
    · exact H22.regs
  have W22 : s22.regs.get .rax = addr (value m a 7) := by
    rw [V22_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f23 : Filled m a 8 s23.mem.read := by
    rw [S22,writeStep H22.live]
    change Filled _ _ _ (s22.mem.writeSize .q _ _).read
    rw [ptr22,W22]
    have hf := he.wordFit (by decide : 7 < 13)
    exact f22.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s22.mem _ (addr (value m a 7)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 7))⟩
      (writeSize_q_unchanged s22.mem _ _ hf)
  have V23_rax : s23.regs.get .rax = word m a 5 := by rw [S22,writeStep H22.live];exact V22_rax
  have V23_r9 : s23.regs.get .r9 = 0 := by rw [S22,writeStep H22.live];exact V22_r9
  obtain ⟨s24,S23⟩ : ∃ b, b = step (readWord .rax .rdi 48 4) s23 := ⟨_,rfl⟩
  have ptr23 : s23.regs.get .rdi + addr 48 = addr (a.view+48) := by
    rw [H23.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs23 : accessOf (readWord .rax .rdi 48 4) s23 = [⟨false,addr (a.view+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr23
  have H24 : At e s24 92 s24.mem := by
    rw [S23,readStep H23.live]
    refine ⟨H23.live,?_,rfl,?_,H23.direction,H23.fp⟩
    · change s23.rip + addr 4 = _
      rw [H23.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H23.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f24 : Filled m a 8 s24.mem.read := by rw [S23,readStep H23.live];exact f23
  have V24_rax : s24.regs.get .rax = word m a 6 := by
    rw [S23,readStep H23.live,Cpu.setRip_regs,setReg_q_same,ptr23]
    rw [readSize_q_eq_ofNat_u64At _ s23.mem.read _ (fun _ => rfl) (he.input (by decide : 6 < 8)),
      f23.input he (by decide : 6 < 8)] <;> rfl
  have V24_r9 : s24.regs.get .r9 = 0 := by rw [S23,readStep H23.live];exact V23_r9
  obtain ⟨s25,S24⟩ : ∃ b, b = step (writeWord .rax .rsi 64 4) s24 := ⟨_,rfl⟩
  have ptr24 : s24.regs.get .rsi + addr 64 = addr (a.out+64) := by
    rw [H24.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs24 : accessOf (writeWord .rax .rsi 64 4) s24 = [⟨true,addr (a.out+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr24
  have H25 : At e s25 96 s25.mem := by
    rw [S24,writeStep H24.live]
    refine ⟨H24.live,?_,rfl,?_,H24.direction,H24.fp⟩
    · change s24.rip + addr 4 = _
      rw [H24.pc,BitVec.add_assoc];rfl
    · exact H24.regs
  have W24 : s24.regs.get .rax = addr (value m a 8) := by
    rw [V24_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f25 : Filled m a 9 s25.mem.read := by
    rw [S24,writeStep H24.live]
    change Filled _ _ _ (s24.mem.writeSize .q _ _).read
    rw [ptr24,W24]
    have hf := he.wordFit (by decide : 8 < 13)
    exact f24.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s24.mem _ (addr (value m a 8)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 8))⟩
      (writeSize_q_unchanged s24.mem _ _ hf)
  have V25_rax : s25.regs.get .rax = word m a 6 := by rw [S24,writeStep H24.live];exact V24_rax
  have V25_r9 : s25.regs.get .r9 = 0 := by rw [S24,writeStep H24.live];exact V24_r9
  obtain ⟨s26,S25⟩ : ∃ b, b = step (readWord .rax .rdi 56 4) s25 := ⟨_,rfl⟩
  have ptr25 : s25.regs.get .rdi + addr 56 = addr (a.view+56) := by
    rw [H25.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have obs25 : accessOf (readWord .rax .rdi 56 4) s25 = [⟨false,addr (a.view+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr25
  have H26 : At e s26 100 s26.mem := by
    rw [S25,readStep H25.live]
    refine ⟨H25.live,?_,rfl,?_,H25.direction,H25.fp⟩
    · change s25.rip + addr 4 = _
      rw [H25.pc,BitVec.add_assoc];rfl
    · intro g x y z
      refine Eq.trans ?_ (H25.regs g x y z)
      cases g <;> first | exact (x rfl).elim | rfl
  have f26 : Filled m a 9 s26.mem.read := by rw [S25,readStep H25.live];exact f25
  have V26_rax : s26.regs.get .rax = word m a 7 := by
    rw [S25,readStep H25.live,Cpu.setRip_regs,setReg_q_same,ptr25]
    rw [readSize_q_eq_ofNat_u64At _ s25.mem.read _ (fun _ => rfl) (he.input (by decide : 7 < 8)),
      f25.input he (by decide : 7 < 8)] <;> rfl
  have V26_r9 : s26.regs.get .r9 = 0 := by rw [S25,readStep H25.live];exact V25_r9
  obtain ⟨s27,S26⟩ : ∃ b, b = step (writeWord .rax .rsi 72 4) s26 := ⟨_,rfl⟩
  have ptr26 : s26.regs.get .rsi + addr 72 = addr (a.out+72) := by
    rw [H26.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs26 : accessOf (writeWord .rax .rsi 72 4) s26 = [⟨true,addr (a.out+72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr26
  have H27 : At e s27 104 s27.mem := by
    rw [S26,writeStep H26.live]
    refine ⟨H26.live,?_,rfl,?_,H26.direction,H26.fp⟩
    · change s26.rip + addr 4 = _
      rw [H26.pc,BitVec.add_assoc];rfl
    · exact H26.regs
  have W26 : s26.regs.get .rax = addr (value m a 9) := by
    rw [V26_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f27 : Filled m a 10 s27.mem.read := by
    rw [S26,writeStep H26.live]
    change Filled _ _ _ (s26.mem.writeSize .q _ _).read
    rw [ptr26,W26]
    have hf := he.wordFit (by decide : 9 < 13)
    exact f26.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s26.mem _ (addr (value m a 9)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 9))⟩
      (writeSize_q_unchanged s26.mem _ _ hf)
  have V27_rax : s27.regs.get .rax = word m a 7 := by rw [S26,writeStep H26.live];exact V26_rax
  have V27_r9 : s27.regs.get .r9 = 0 := by rw [S26,writeStep H26.live];exact V26_r9
  obtain ⟨s28,S27⟩ : ∃ b, b = step (writeWord .r9 .rsi 80 4) s27 := ⟨_,rfl⟩
  have ptr27 : s27.regs.get .rsi + addr 80 = addr (a.out+80) := by
    rw [H27.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs27 : accessOf (writeWord .r9 .rsi 80 4) s27 = [⟨true,addr (a.out+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr27
  have H28 : At e s28 108 s28.mem := by
    rw [S27,writeStep H27.live]
    refine ⟨H27.live,?_,rfl,?_,H27.direction,H27.fp⟩
    · change s27.rip + addr 4 = _
      rw [H27.pc,BitVec.add_assoc];rfl
    · exact H27.regs
  have W27 : s27.regs.get .r9 = addr (value m a 10) := by
    rw [V27_r9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f28 : Filled m a 11 s28.mem.read := by
    rw [S27,writeStep H27.live]
    change Filled _ _ _ (s27.mem.writeSize .q _ _).read
    rw [ptr27,W27]
    have hf := he.wordFit (by decide : 10 < 13)
    exact f27.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s27.mem _ (addr (value m a 10)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 10))⟩
      (writeSize_q_unchanged s27.mem _ _ hf)
  have V28_rax : s28.regs.get .rax = word m a 7 := by rw [S27,writeStep H27.live];exact V27_rax
  have V28_r9 : s28.regs.get .r9 = 0 := by rw [S27,writeStep H27.live];exact V27_r9
  obtain ⟨s29,S28⟩ : ∃ b, b = step (writeWord .r9 .rsi 88 4) s28 := ⟨_,rfl⟩
  have ptr28 : s28.regs.get .rsi + addr 88 = addr (a.out+88) := by
    rw [H28.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs28 : accessOf (writeWord .r9 .rsi 88 4) s28 = [⟨true,addr (a.out+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr28
  have H29 : At e s29 112 s29.mem := by
    rw [S28,writeStep H28.live]
    refine ⟨H28.live,?_,rfl,?_,H28.direction,H28.fp⟩
    · change s28.rip + addr 4 = _
      rw [H28.pc,BitVec.add_assoc];rfl
    · exact H28.regs
  have W28 : s28.regs.get .r9 = addr (value m a 11) := by
    rw [V28_r9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f29 : Filled m a 12 s29.mem.read := by
    rw [S28,writeStep H28.live]
    change Filled _ _ _ (s28.mem.writeSize .q _ _).read
    rw [ptr28,W28]
    have hf := he.wordFit (by decide : 11 < 13)
    exact f28.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s28.mem _ (addr (value m a 11)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 11))⟩
      (writeSize_q_unchanged s28.mem _ _ hf)
  have V29_rax : s29.regs.get .rax = word m a 7 := by rw [S28,writeStep H28.live];exact V28_rax
  have V29_r9 : s29.regs.get .r9 = 0 := by rw [S28,writeStep H28.live];exact V28_r9
  obtain ⟨s30,S29⟩ : ∃ b, b = step (writeWord .r9 .rsi 96 4) s29 := ⟨_,rfl⟩
  have ptr29 : s29.regs.get .rsi + addr 96 = addr (a.out+96) := by
    rw [H29.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add]
  have obs29 : accessOf (writeWord .r9 .rsi 96 4) s29 = [⟨true,addr (a.out+96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr29
  have H30 : At e s30 116 s30.mem := by
    rw [S29,writeStep H29.live]
    refine ⟨H29.live,?_,rfl,?_,H29.direction,H29.fp⟩
    · change s29.rip + addr 4 = _
      rw [H29.pc,BitVec.add_assoc];rfl
    · exact H29.regs
  have W29 : s29.regs.get .r9 = addr (value m a 12) := by
    rw [V29_r9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  have f30 : Filled m a 13 s30.mem.read := by
    rw [S29,writeStep H29.live]
    change Filled _ _ _ (s29.mem.writeSize .q _ _).read
    rw [ptr29,W29]
    have hf := he.wordFit (by decide : 12 < 13)
    exact f29.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s29.mem _ (addr (value m a 12)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 12))⟩
      (writeSize_q_unchanged s29.mem _ _ hf)
  have V30_rax : s30.regs.get .rax = word m a 7 := by rw [S29,writeStep H29.live];exact V29_rax
  have V30_r9 : s30.regs.get .r9 = 0 := by rw [S29,writeStep H29.live];exact V29_r9
  refine prepend ha H0 (loaded ha f0.frame) (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr (a.view+0),8⟩]) obs0 ?_
  refine prepend ha H1 (loaded ha f1.frame) (op := readWord .r9 .rdi 8 4) rfl (by decide) S1
    rfl rfl rfl (items := [⟨false,addr (a.view+8),8⟩]) obs1 ?_
  refine prepend ha H2 (loaded ha f2.frame) (op := readWord .rcx .rdi 16 4) rfl (by decide) S2
    rfl rfl rfl (items := [⟨false,addr (a.view+16),8⟩]) obs2 ?_
  refine prepend ha H3 (loaded ha f3.frame) (op := readWord .r8 .rdi 24 4) rfl (by decide) S3
    rfl rfl rfl (items := [⟨false,addr (a.view+24),8⟩]) obs3 ?_
  refine prepend ha H4 (loaded ha f4.frame) (op := writeWord .r9 .rsi 0 3) rfl (by decide) S4
    rfl rfl rfl (items := [⟨true,addr (a.out+0),8⟩]) obs4 ?_
  refine prepend ha H5 (loaded ha f5.frame) (op := clear .r9) rfl (by decide) S5
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H6 (loaded ha f6.frame) (op := shift) rfl (by decide) S6
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H7 (loaded ha f7.frame) (op := cmpSlot) rfl (by decide) S7
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H8 (loaded ha f8.frame) (op := choose .ne .r8 .r9) rfl (by decide) S8
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H9 (loaded ha f9.frame) (op := writeWord .rax .rsi 8 4) rfl (by decide) S9
    rfl rfl rfl (items := [⟨true,addr (a.out+8),8⟩]) obs9 ?_
  refine prepend ha H10 (loaded ha f10.frame) (op := writeWord .r8 .rsi 16 4) rfl (by decide) S10
    rfl rfl rfl (items := [⟨true,addr (a.out+16),8⟩]) obs10 ?_
  refine prepend ha H11 (loaded ha f11.frame) (op := full) rfl (by decide) S11
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H12 (loaded ha f12.frame) (op := diff) rfl (by decide) S12
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H13 (loaded ha f13.frame) (op := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩) rfl (by decide) S13
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H14 (loaded ha f14.frame) (op := choose .ne .rax .rcx) rfl (by decide) S14
    rfl rfl rfl (items := [] ) rfl ?_
  refine prepend ha H15 (loaded ha f15.frame) (op := writeWord .rax .rsi 24 4) rfl (by decide) S15
    rfl rfl rfl (items := [⟨true,addr (a.out+24),8⟩]) obs15 ?_
  refine prepend ha H16 (loaded ha f16.frame) (op := readWord .rax .rdi 0 3) rfl (by decide) S16
    rfl rfl rfl (items := [⟨false,addr (a.view+0),8⟩]) obs16 ?_
  refine prepend ha H17 (loaded ha f17.frame) (op := writeWord .rax .rsi 32 4) rfl (by decide) S17
    rfl rfl rfl (items := [⟨true,addr (a.out+32),8⟩]) obs17 ?_
  refine prepend ha H18 (loaded ha f18.frame) (op := writeWord .r9 .rsi 40 4) rfl (by decide) S18
    rfl rfl rfl (items := [⟨true,addr (a.out+40),8⟩]) obs18 ?_
  refine prepend ha H19 (loaded ha f19.frame) (op := readWord .rax .rdi 32 4) rfl (by decide) S19
    rfl rfl rfl (items := [⟨false,addr (a.view+32),8⟩]) obs19 ?_
  refine prepend ha H20 (loaded ha f20.frame) (op := writeWord .rax .rsi 48 4) rfl (by decide) S20
    rfl rfl rfl (items := [⟨true,addr (a.out+48),8⟩]) obs20 ?_
  refine prepend ha H21 (loaded ha f21.frame) (op := readWord .rax .rdi 40 4) rfl (by decide) S21
    rfl rfl rfl (items := [⟨false,addr (a.view+40),8⟩]) obs21 ?_
  refine prepend ha H22 (loaded ha f22.frame) (op := writeWord .rax .rsi 56 4) rfl (by decide) S22
    rfl rfl rfl (items := [⟨true,addr (a.out+56),8⟩]) obs22 ?_
  refine prepend ha H23 (loaded ha f23.frame) (op := readWord .rax .rdi 48 4) rfl (by decide) S23
    rfl rfl rfl (items := [⟨false,addr (a.view+48),8⟩]) obs23 ?_
  refine prepend ha H24 (loaded ha f24.frame) (op := writeWord .rax .rsi 64 4) rfl (by decide) S24
    rfl rfl rfl (items := [⟨true,addr (a.out+64),8⟩]) obs24 ?_
  refine prepend ha H25 (loaded ha f25.frame) (op := readWord .rax .rdi 56 4) rfl (by decide) S25
    rfl rfl rfl (items := [⟨false,addr (a.view+56),8⟩]) obs25 ?_
  refine prepend ha H26 (loaded ha f26.frame) (op := writeWord .rax .rsi 72 4) rfl (by decide) S26
    rfl rfl rfl (items := [⟨true,addr (a.out+72),8⟩]) obs26 ?_
  refine prepend ha H27 (loaded ha f27.frame) (op := writeWord .r9 .rsi 80 4) rfl (by decide) S27
    rfl rfl rfl (items := [⟨true,addr (a.out+80),8⟩]) obs27 ?_
  refine prepend ha H28 (loaded ha f28.frame) (op := writeWord .r9 .rsi 88 4) rfl (by decide) S28
    rfl rfl rfl (items := [⟨true,addr (a.out+88),8⟩]) obs28 ?_
  refine prepend ha H29 (loaded ha f29.frame) (op := writeWord .r9 .rsi 96 4) rfl (by decide) S29
    rfl rfl rfl (items := [⟨true,addr (a.out+96),8⟩]) obs29 ?_
  obtain ⟨s31,S30⟩ : ∃ b, b = step zeroStatus s30 := ⟨_,rfl⟩
  obtain ⟨H31,v31⟩ := zeroed H30 S30
  exact prepend ha H30 (loaded ha f30.frame) (op := zeroStatus) rfl (by decide) S30
    rfl rfl rfl (items := []) rfl (done ha 118 rfl (by decide) s31 H31 0 v31 ⟨f30.finish he,f30.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact accessInside (off := 0) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 8) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 16) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 24) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 8) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 16) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 24) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 0) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 32) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 40) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 32) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 48) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 40) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 56) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 48) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 64) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 56) (len := 8) (w := false) he.viewFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 72) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 80) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 88) (len := 8) (w := true) he.outFit (by decide) hp
  · rw [← hwrite];exact accessInside (off := 96) (len := 8) (w := true) he.outFit (by decide) hp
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
            steps := Nat.le_refl 32 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeArchiveQueue.ControlTrace (machine) controlExecution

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
      · change ¬Within 0x20038 64 p; unfold Within; omega
      · change ¬(Within 0x30000 104 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 104 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_archive_queue
