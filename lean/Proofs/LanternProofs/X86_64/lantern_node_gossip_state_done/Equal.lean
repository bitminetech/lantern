import LanternReference.NodeGossipStateDone
import LanternModels.X86_64.lantern_node_gossip_state_doneImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_gossip_state_done

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeGossipStateDone Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 27

abbrev imageBytes := lantern_node_gossip_state_done.bytes0
private abbrev bodyLen := 93

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev copyUses : Instr := ⟨.mov .q (.reg .r9) (.reg .r8),3⟩
private abbrev subOne : Instr := ⟨.bin .sub .q (.reg .r9) (.imm 1),4⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private abbrev testId : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
private abbrev cmpKey : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
private def writeUses (off : Nat) : Instr := ⟨.mov .q (.mem {base := some .rsi,disp := addr off}) (.reg .r9),4⟩
private def release : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax),3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, clear .r10, [0x45, 0x31, 0xd2]),
   (6, readWord .rcx .rsi 0 3, [0x48, 0x8b, 0x0e]),
   (9, readWord .r8 .rsi 48 4, [0x4c, 0x8b, 0x46, 0x30]),
   (13, copyUses, [0x4d, 0x89, 0xc1]),
   (16, subOne, [0x49, 0x83, 0xe9, 0x01]),
   (20, choose .b .r9 .r8, [0x4d, 0x0f, 0x42, 0xc8]),
   (24, testId, [0x48, 0x85, 0xc0]),
   (27, choose .e .r9 .r8, [0x4d, 0x0f, 0x44, 0xc8]),
   (31, cmpKey, [0x48, 0x39, 0xc8]),
   (34, choose .ne .r9 .r8, [0x4d, 0x0f, 0x45, 0xc8]),
   (38, choose .e .rax .r10, [0x49, 0x0f, 0x44, 0xc2]),
   (42, writeUses 48, [0x4c, 0x89, 0x4e, 0x30]),
   (46, readWord .rcx .rsi 56 4, [0x48, 0x8b, 0x4e, 0x38]),
   (50, readWord .r8 .rsi 104 4, [0x4c, 0x8b, 0x46, 0x68]),
   (54, copyUses, [0x4d, 0x89, 0xc1]),
   (57, subOne, [0x49, 0x83, 0xe9, 0x01]),
   (61, choose .b .r9 .r8, [0x4d, 0x0f, 0x42, 0xc8]),
   (65, testId, [0x48, 0x85, 0xc0]),
   (68, choose .e .r9 .r8, [0x4d, 0x0f, 0x44, 0xc8]),
   (72, cmpKey, [0x48, 0x39, 0xc8]),
   (75, choose .ne .r9 .r8, [0x4d, 0x0f, 0x45, 0xc8]),
   (79, choose .e .rax .r10, [0x49, 0x0f, 0x44, 0xc2]),
   (83, writeUses 104, [0x4c, 0x89, 0x4e, 0x68]),
   (87, release, [0x48, 0x89, 0x02]),
   (90, zeroStatus, [0x31, 0xc0]),
   (92, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10) → t.regs.get g = s.regs.get g)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10) := by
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



private theorem releaseStep {s : Cpu} (h : s.ms = none) :
    step release s = (s.writeMem .q (s.regs.get .rdx + addr 0) (s.regs.get .rax)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,release,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl



private theorem writeUsesStep {s : Cpu} (h : s.ms = none) (d : Nat) :
    step (writeUses d) s =
      (s.writeMem .q (s.regs.get .rsi + addr d) (s.regs.get .r9)).setRip (s.rip + addr 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeUses,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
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


private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem neq (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq]
  bv_omega



private theorem cmpStep (s : Cpu) (h : Live s) :
    step cmpKey s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl


private theorem subStep (s : Cpu) (h : Live s) :
    step subOne s = next {put s .r9 ((s.regs.get .r9) - 1) with flags := Flags.sub .q (s.regs.get .r9) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl


private theorem copyStep (s : Cpu) (h : Live s) :
    step copyUses s = next (put s .r9 (s.regs.get .r8)) 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,getReg_q,Value.writeView,trunc_q] <;> rfl

private theorem chooseStep (s : Cpu) (h : Live s) (cc : Cc) (d x : GPR) :
    step (choose cc d x) s = next (put s d
       (if cc.eval s.flags then s.regs.get x else s.regs.get d)) 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,choose,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q,Cpu.setReg,Value.writeView,trunc_q]
  <;> rfl

private theorem arithmetic (id key n : Val) :
    (if id ≠ key then n else if id = 0 then n else if n < 1 then n else n-1) = decrease id key n := by
  have h : n < 1 ↔ n = 0 := by bv_omega
  by_cases eq : id = key
  · rw [ite_eq_right (fun h => h eq)]
    by_cases z : id = 0
    · rw [ite_eq_left z,decrease,ite_eq_right (fun k => k.2.1 z)]
    rw [ite_eq_right z,decrease]
    by_cases less : n < 1
    · rw [ite_eq_left less,ite_eq_right (fun k => k.2.2 (h.mp less))]
    · rw [ite_eq_right less,ite_eq_left ⟨eq,z,fun he => less (h.mpr he)⟩]
  · rw [ite_eq_left eq,decrease,ite_eq_right (fun k => eq k.1)]

variable {e : Env} {m : Memory} {a : Args}

private theorem compute0 (ha : admitted e m a) {s0 : Cpu} (H0 : At e s0 13 s0.mem)
    (bytes : bytesLoaded imageBytes e.base s0.mem) (id k n : Val)
    (id0 : s0.regs.get .rax = id) (key0 : s0.regs.get .rcx = k)
    (use0 : s0.regs.get .r8 = n) (zero : s0.regs.get .r10 = 0)
    (log : Log) (acc : List DataAccess)
    (nextRun : ∀ t, At e t 42 s0.mem → t.regs.get .rax = rest id k →
      t.regs.get .r9 = decrease id k n → t.regs.get .r10 = 0 → Runs e m a t log acc) :
    Runs e m a s0 ((e.base+addr 13,copyUses) ::
      (e.base+addr 16,subOne) ::
      (e.base+addr 20,choose .b .r9 .r8) ::
      (e.base+addr 24,testId) ::
      (e.base+addr 27,choose .e .r9 .r8) ::
      (e.base+addr 31,cmpKey) ::
      (e.base+addr 34,choose .ne .r9 .r8) ::
      (e.base+addr 38,choose .e .rax .r10) ::
      log) acc := by
  let s1 := next (put s0 .r9 n) 3
  let s2 := next {put s1 .r9 (n-1) with flags := Flags.sub .q n 1 s1.flags} 4
  let z := if n < 1 then n else n-1
  let s3 := next (put s2 .r9 z) 4
  let s4 := tested s3 .rax
  let s5 := next (put s4 .r9 (if id = 0 then n else z)) 4
  let s6 := next {s5 with flags := Flags.sub .q id k s5.flags} 3
  let s7 := next (put s6 .r9 (decrease id k n)) 4
  let s8 := next (put s7 .rax (rest id k)) 4
  have H1 : At e s1 16 s0.mem := by
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s0.regs .r9 g n (Ne.symm z'.2.1)
  have H2 : At e s2 20 s0.mem := by
    refine H1.same (len := 4) H1.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s1.regs .r9 g (n-1) (Ne.symm z'.2.1)
  have H3 : At e s3 24 s0.mem := by
    refine H2.same (len := 4) H2.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s2.regs .r9 g z (Ne.symm z'.2.1)
  have H4 : At e s4 27 s0.mem := by
    refine H3.same (len := 3) H3.live rfl rfl ?_ rfl rfl
    intro g x y z'
    rfl
  have H5 : At e s5 31 s0.mem := by
    refine H4.same (len := 4) H4.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s4.regs .r9 g (if id = 0 then n else z) (Ne.symm z'.2.1)
  have H6 : At e s6 34 s0.mem := by
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g x y z'
    rfl
  have H7 : At e s7 38 s0.mem := by
    refine H6.same (len := 4) H6.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s6.regs .r9 g (decrease id k n) (Ne.symm z'.2.1)
  have H8 : At e s8 42 s0.mem := by
    refine H7.same (len := 4) H7.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s7.regs .rax g (rest id k) (Ne.symm x)
  have S0 : s1 = step copyUses s0 := by rw [copyStep _ H0.live,use0]
  have S1 : s2 = step subOne s1 := by rw [subStep _ H1.live,show s1.regs.get .r9 = n by rfl]
  have S2 : s3 = step (choose .b .r9 .r8) s2 := by
    have cc : Cc.eval .b s2.flags = decide (n < 1) := ccBelow n 1 s1.flags
    rw [chooseStep _ H2.live,cc,chooseVal,show s2.regs.get .r8 = n from use0]
    rfl
  have S3 : s4 = step testId s3 := (doTest s3 .rax H3.live).symm
  have S4 : s5 = step (choose .e .r9 .r8) s4 := by
    have cc : Cc.eval .e s4.flags = decide (id = 0) := by
      rw [← id0];exact testFlag s3 .rax
    rw [chooseStep _ H4.live,cc,chooseVal,show s4.regs.get .r8 = n from use0]
    rfl
  have S5 : s6 = step cmpKey s5 := by
    rw [cmpStep _ H5.live,show s5.regs.get .rax = id from id0,show s5.regs.get .rcx = k from key0]
  have S6 : s7 = step (choose .ne .r9 .r8) s6 := by
    have cc : Cc.eval .ne s6.flags = decide (id ≠ k) := neq id k s5.flags
    rw [chooseStep _ H6.live,cc,chooseVal,show s6.regs.get .r8 = n from use0]
    have v : (if id ≠ k then n else s6.regs.get .r9) = decrease id k n := arithmetic id k n
    rw [v]
  have S7 : s8 = step (choose .e .rax .r10) s7 := by
    have cc : Cc.eval .e s7.flags = decide (id = k) := cc_eq id k s5.flags
    rw [chooseStep _ H7.live,cc,chooseVal,show s7.regs.get .r10 = 0 from zero,show s7.regs.get .rax = id from id0]
    rfl
  refine prepend ha H0 bytes (op := copyUses) rfl (by decide) S0
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H1 bytes (op := subOne) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 bytes (op := choose .b .r9 .r8) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 bytes (op := testId) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H4 bytes (op := choose .e .r9 .r8) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 bytes (op := cmpKey) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 bytes (op := choose .ne .r9 .r8) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 bytes (op := choose .e .rax .r10) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  exact nextRun _ H8 rfl rfl zero

private theorem compute1 (ha : admitted e m a) {s0 : Cpu} (H0 : At e s0 54 s0.mem)
    (bytes : bytesLoaded imageBytes e.base s0.mem) (id k n : Val)
    (id0 : s0.regs.get .rax = id) (key0 : s0.regs.get .rcx = k)
    (use0 : s0.regs.get .r8 = n) (zero : s0.regs.get .r10 = 0)
    (log : Log) (acc : List DataAccess)
    (nextRun : ∀ t, At e t 83 s0.mem → t.regs.get .rax = rest id k →
      t.regs.get .r9 = decrease id k n → t.regs.get .r10 = 0 → Runs e m a t log acc) :
    Runs e m a s0 ((e.base+addr 54,copyUses) ::
      (e.base+addr 57,subOne) ::
      (e.base+addr 61,choose .b .r9 .r8) ::
      (e.base+addr 65,testId) ::
      (e.base+addr 68,choose .e .r9 .r8) ::
      (e.base+addr 72,cmpKey) ::
      (e.base+addr 75,choose .ne .r9 .r8) ::
      (e.base+addr 79,choose .e .rax .r10) ::
      log) acc := by
  let s1 := next (put s0 .r9 n) 3
  let s2 := next {put s1 .r9 (n-1) with flags := Flags.sub .q n 1 s1.flags} 4
  let z := if n < 1 then n else n-1
  let s3 := next (put s2 .r9 z) 4
  let s4 := tested s3 .rax
  let s5 := next (put s4 .r9 (if id = 0 then n else z)) 4
  let s6 := next {s5 with flags := Flags.sub .q id k s5.flags} 3
  let s7 := next (put s6 .r9 (decrease id k n)) 4
  let s8 := next (put s7 .rax (rest id k)) 4
  have H1 : At e s1 57 s0.mem := by
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s0.regs .r9 g n (Ne.symm z'.2.1)
  have H2 : At e s2 61 s0.mem := by
    refine H1.same (len := 4) H1.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s1.regs .r9 g (n-1) (Ne.symm z'.2.1)
  have H3 : At e s3 65 s0.mem := by
    refine H2.same (len := 4) H2.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s2.regs .r9 g z (Ne.symm z'.2.1)
  have H4 : At e s4 68 s0.mem := by
    refine H3.same (len := 3) H3.live rfl rfl ?_ rfl rfl
    intro g x y z'
    rfl
  have H5 : At e s5 72 s0.mem := by
    refine H4.same (len := 4) H4.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s4.regs .r9 g (if id = 0 then n else z) (Ne.symm z'.2.1)
  have H6 : At e s6 75 s0.mem := by
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g x y z'
    rfl
  have H7 : At e s7 79 s0.mem := by
    refine H6.same (len := 4) H6.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s6.regs .r9 g (decrease id k n) (Ne.symm z'.2.1)
  have H8 : At e s8 83 s0.mem := by
    refine H7.same (len := 4) H7.live rfl rfl ?_ rfl rfl
    intro g x y z'
    exact Regs.get_set_ne s7.regs .rax g (rest id k) (Ne.symm x)
  have S0 : s1 = step copyUses s0 := by rw [copyStep _ H0.live,use0]
  have S1 : s2 = step subOne s1 := by rw [subStep _ H1.live,show s1.regs.get .r9 = n by rfl]
  have S2 : s3 = step (choose .b .r9 .r8) s2 := by
    have cc : Cc.eval .b s2.flags = decide (n < 1) := ccBelow n 1 s1.flags
    rw [chooseStep _ H2.live,cc,chooseVal,show s2.regs.get .r8 = n from use0]
    rfl
  have S3 : s4 = step testId s3 := (doTest s3 .rax H3.live).symm
  have S4 : s5 = step (choose .e .r9 .r8) s4 := by
    have cc : Cc.eval .e s4.flags = decide (id = 0) := by
      rw [← id0];exact testFlag s3 .rax
    rw [chooseStep _ H4.live,cc,chooseVal,show s4.regs.get .r8 = n from use0]
    rfl
  have S5 : s6 = step cmpKey s5 := by
    rw [cmpStep _ H5.live,show s5.regs.get .rax = id from id0,show s5.regs.get .rcx = k from key0]
  have S6 : s7 = step (choose .ne .r9 .r8) s6 := by
    have cc : Cc.eval .ne s6.flags = decide (id ≠ k) := neq id k s5.flags
    rw [chooseStep _ H6.live,cc,chooseVal,show s6.regs.get .r8 = n from use0]
    have v : (if id ≠ k then n else s6.regs.get .r9) = decrease id k n := arithmetic id k n
    rw [v]
  have S7 : s8 = step (choose .e .rax .r10) s7 := by
    have cc : Cc.eval .e s7.flags = decide (id = k) := cc_eq id k s5.flags
    rw [chooseStep _ H7.live,cc,chooseVal,show s7.regs.get .r10 = 0 from zero,show s7.regs.get .rax = id from id0]
    rfl
  refine prepend ha H0 bytes (op := copyUses) rfl (by decide) S0
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H1 bytes (op := subOne) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 bytes (op := choose .b .r9 .r8) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 bytes (op := testId) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H4 bytes (op := choose .e .r9 .r8) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 bytes (op := cmpKey) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 bytes (op := choose .ne .r9 .r8) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 bytes (op := choose .e .rax .r10) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  exact nextRun _ H8 rfl rfl zero

private theorem row0 (ha : admitted e m a) (he : Entry m a) {s0 : Cpu}
    (H0 : At e s0 6 s0.mem) (filled : Filled m a 0 s0.mem.read)
    (val : s0.regs.get .rax = word m a.id) (zero : s0.regs.get .r10 = 0)
    (key : u64At s0.mem.read (a.rows+0) = u64At m (a.rows+0))
    (count : u64At s0.mem.read (a.rows+48) = u64At m (a.rows+48))
    (log : Log) (acc : List DataAccess)
    (nextRun : ∀ t, At e t 46 t.mem → Filled m a 1 t.mem.read →
      t.regs.get .rax = leftId m a → t.regs.get .r10 = 0 →
      (∀ p, ¬Within (a.rows+48) 8 p → t.mem.read p = s0.mem.read p) → Runs e m a t log acc) :
    Runs e m a s0 ((e.base+addr 6,readWord .rcx .rsi 0 3) ::
      (e.base+addr 9,readWord .r8 .rsi 48 4) ::
      (e.base+addr 13,copyUses) ::
      (e.base+addr 16,subOne) ::
      (e.base+addr 20,choose .b .r9 .r8) ::
      (e.base+addr 24,testId) ::
      (e.base+addr 27,choose .e .r9 .r8) ::
      (e.base+addr 31,cmpKey) ::
      (e.base+addr 34,choose .ne .r9 .r8) ::
      (e.base+addr 38,choose .e .rax .r10) ::
      (e.base+addr 42,writeUses 48) ::
      log)
      (⟨false,addr (a.rows+0),8⟩ ::
      ⟨false,addr (a.rows+48),8⟩ ::
      ⟨true,addr (a.rows+48),8⟩ ::
      acc) := by
  have bytes : bytesLoaded imageBytes e.base s0.mem := loaded ha filled.frame
  have rows : e.cpu.regs.get .rsi = addr a.rows := ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rcx .rsi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 9 s0.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr0 : s0.regs.get .rsi + addr 0 = addr (a.rows+0) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),rows,← BitVec.ofNat_add]
  have value1 : s1.regs.get .rcx = word m (a.rows+0) := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read _ (fun _ => rfl) (he.sub (by decide)),key]
    rfl
  have obs0 : accessOf (readWord .rcx .rsi 0 3) s0 = [⟨false,addr (a.rows+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H0.regs _ (by decide) (by decide) (by decide)).trans rows
  obtain ⟨s2,S1⟩ : ∃ b, b = step (readWord .r8 .rsi 48 4) s1 := ⟨_,rfl⟩
  have H2 : At e s2 13 s0.mem := by
    rw [S1,readStep H1.live]
    refine H1.same (len := 4) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have ptr1 : s1.regs.get .rsi + addr 48 = addr (a.rows+48) := by
    rw [H1.regs _ (by decide) (by decide) (by decide),rows,← BitVec.ofNat_add]
  have value2 : s2.regs.get .r8 = word m (a.rows+48) := by
    rw [S1,readStep H1.live,Cpu.setRip_regs,setReg_q_same,ptr1,H1.memory]
    rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read _ (fun _ => rfl) (he.sub (by decide)),count]
    rfl
  have obs1 : accessOf (readWord .r8 .rsi 48 4) s1 = [⟨false,addr (a.rows+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr1
  have id2 : s2.regs.get .rax = word m a.id := by
    rw [S1,readStep H1.live,S0,readStep H0.live];exact val
  have key2 : s2.regs.get .rcx = word m (a.rows+0) := by
    rw [S1,readStep H1.live];exact value1
  have zero2 : s2.regs.get .r10 = 0 := by
    rw [S1,readStep H1.live,S0,readStep H0.live];exact zero
  refine prepend ha H0 bytes (op := readWord .rcx .rsi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr (a.rows+0),8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := readWord .r8 .rsi 48 4) rfl (by decide) S1
    rfl rfl rfl (items := [⟨false,addr (a.rows+48),8⟩]) obs1 ?_
  refine compute0 ha (s0 := s2) (by exact ⟨H2.live,H2.pc,rfl,H2.regs,H2.direction,H2.fp⟩)
    (H2.memory.symm ▸ bytes) _ _ _ id2 key2 value2 zero2 _ _ ?_
  intro s10 H10 rest10 value10 zero10
  have mem : s10.mem = s0.mem := H10.memory.trans H2.memory
  have ptr10 : s10.regs.get .rsi + addr 48 = addr (a.rows+48) := by
    rw [H10.regs _ (by decide) (by decide) (by decide),rows,← BitVec.ofNat_add]
  obtain ⟨s11,S10⟩ : ∃ t, t = step (writeUses 48) s10 := ⟨_,rfl⟩
  have H11 : At e s11 46 s11.mem := by
    rw [S10,writeUsesStep H10.live]
    refine ⟨H10.live,?_,rfl,H10.regs,H10.direction,H10.fp⟩
    change s10.rip + addr 4 = _
    rw [H10.pc,BitVec.add_assoc];rfl
  have written : s11.mem = s0.mem.writeSize .q (addr (a.rows+48)) (output m a 0) := by
    rw [S10,writeUsesStep H10.live,ptr10,value10,← mem];rfl
  have outside : ∀ p, ¬Within (a.rows+48) 8 p → s11.mem.read p = s0.mem.read p := by
    rw [written];exact writeSize_q_unchanged _ _ _ (he.sub (by decide))
  have fill : Filled m a 1 s11.mem.read := by
    refine filled.next he (by decide) ?_ outside
    rw [written];exact ⟨valueLt _ _ _,readLE_write8 _ _ _ (he.sub (by decide : 48+8 ≤ 112))⟩
  have obs10 : accessOf (writeUses 48) s10 = [⟨true,addr (a.rows+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeUses,Ea.addr,Ea.offset]
    <;> exact ptr10
  refine prepend ha H10 (mem.symm ▸ bytes) (op := writeUses 48) rfl (by decide) S10
    rfl rfl rfl (items := [⟨true,addr (a.rows+48),8⟩]) obs10 ?_
  refine nextRun s11 H11 fill ?_ ?_ outside
  · rw [S10,writeUsesStep H10.live];exact rest10
  · rw [S10,writeUsesStep H10.live];exact zero10

private theorem row1 (ha : admitted e m a) (he : Entry m a) {s0 : Cpu}
    (H0 : At e s0 46 s0.mem) (filled : Filled m a 1 s0.mem.read)
    (val : s0.regs.get .rax = leftId m a) (zero : s0.regs.get .r10 = 0)
    (key : u64At s0.mem.read (a.rows+56) = u64At m (a.rows+56))
    (count : u64At s0.mem.read (a.rows+104) = u64At m (a.rows+104))
    (log : Log) (acc : List DataAccess)
    (nextRun : ∀ t, At e t 87 t.mem → Filled m a 2 t.mem.read →
      t.regs.get .rax = output m a 2 → t.regs.get .r10 = 0 →
      (∀ p, ¬Within (a.rows+104) 8 p → t.mem.read p = s0.mem.read p) → Runs e m a t log acc) :
    Runs e m a s0 ((e.base+addr 46,readWord .rcx .rsi 56 4) ::
      (e.base+addr 50,readWord .r8 .rsi 104 4) ::
      (e.base+addr 54,copyUses) ::
      (e.base+addr 57,subOne) ::
      (e.base+addr 61,choose .b .r9 .r8) ::
      (e.base+addr 65,testId) ::
      (e.base+addr 68,choose .e .r9 .r8) ::
      (e.base+addr 72,cmpKey) ::
      (e.base+addr 75,choose .ne .r9 .r8) ::
      (e.base+addr 79,choose .e .rax .r10) ::
      (e.base+addr 83,writeUses 104) ::
      log)
      (⟨false,addr (a.rows+56),8⟩ ::
      ⟨false,addr (a.rows+104),8⟩ ::
      ⟨true,addr (a.rows+104),8⟩ ::
      acc) := by
  have bytes : bytesLoaded imageBytes e.base s0.mem := loaded ha filled.frame
  have rows : e.cpu.regs.get .rsi = addr a.rows := ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rcx .rsi 56 4) s0 := ⟨_,rfl⟩
  have H1 : At e s1 50 s0.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 4) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr0 : s0.regs.get .rsi + addr 56 = addr (a.rows+56) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),rows,← BitVec.ofNat_add]
  have value1 : s1.regs.get .rcx = word m (a.rows+56) := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read _ (fun _ => rfl) (he.sub (by decide)),key]
    rfl
  have obs0 : accessOf (readWord .rcx .rsi 56 4) s0 = [⟨false,addr (a.rows+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr0
  obtain ⟨s2,S1⟩ : ∃ b, b = step (readWord .r8 .rsi 104 4) s1 := ⟨_,rfl⟩
  have H2 : At e s2 54 s0.mem := by
    rw [S1,readStep H1.live]
    refine H1.same (len := 4) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have ptr1 : s1.regs.get .rsi + addr 104 = addr (a.rows+104) := by
    rw [H1.regs _ (by decide) (by decide) (by decide),rows,← BitVec.ofNat_add]
  have value2 : s2.regs.get .r8 = word m (a.rows+104) := by
    rw [S1,readStep H1.live,Cpu.setRip_regs,setReg_q_same,ptr1,H1.memory]
    rw [readSize_q_eq_ofNat_u64At s0.mem s0.mem.read _ (fun _ => rfl) (he.sub (by decide)),count]
    rfl
  have obs1 : accessOf (readWord .r8 .rsi 104 4) s1 = [⟨false,addr (a.rows+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr1
  have id2 : s2.regs.get .rax = leftId m a := by
    rw [S1,readStep H1.live,S0,readStep H0.live];exact val
  have key2 : s2.regs.get .rcx = word m (a.rows+56) := by
    rw [S1,readStep H1.live];exact value1
  have zero2 : s2.regs.get .r10 = 0 := by
    rw [S1,readStep H1.live,S0,readStep H0.live];exact zero
  refine prepend ha H0 bytes (op := readWord .rcx .rsi 56 4) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr (a.rows+56),8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := readWord .r8 .rsi 104 4) rfl (by decide) S1
    rfl rfl rfl (items := [⟨false,addr (a.rows+104),8⟩]) obs1 ?_
  refine compute1 ha (s0 := s2) (by exact ⟨H2.live,H2.pc,rfl,H2.regs,H2.direction,H2.fp⟩)
    (H2.memory.symm ▸ bytes) _ _ _ id2 key2 value2 zero2 _ _ ?_
  intro s10 H10 rest10 value10 zero10
  have mem : s10.mem = s0.mem := H10.memory.trans H2.memory
  have ptr10 : s10.regs.get .rsi + addr 104 = addr (a.rows+104) := by
    rw [H10.regs _ (by decide) (by decide) (by decide),rows,← BitVec.ofNat_add]
  obtain ⟨s11,S10⟩ : ∃ t, t = step (writeUses 104) s10 := ⟨_,rfl⟩
  have H11 : At e s11 87 s11.mem := by
    rw [S10,writeUsesStep H10.live]
    refine ⟨H10.live,?_,rfl,H10.regs,H10.direction,H10.fp⟩
    change s10.rip + addr 4 = _
    rw [H10.pc,BitVec.add_assoc];rfl
  have written : s11.mem = s0.mem.writeSize .q (addr (a.rows+104)) (output m a 1) := by
    rw [S10,writeUsesStep H10.live,ptr10,value10,← mem];rfl
  have outside : ∀ p, ¬Within (a.rows+104) 8 p → s11.mem.read p = s0.mem.read p := by
    rw [written];exact writeSize_q_unchanged _ _ _ (he.sub (by decide))
  have fill : Filled m a 2 s11.mem.read := by
    refine filled.next he (by decide) ?_ outside
    rw [written];exact ⟨valueLt _ _ _,readLE_write8 _ _ _ (he.sub (by decide : 104+8 ≤ 112))⟩
  have obs10 : accessOf (writeUses 104) s10 = [⟨true,addr (a.rows+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeUses,Ea.addr,Ea.offset]
    <;> exact ptr10
  refine prepend ha H10 (mem.symm ▸ bytes) (op := writeUses 104) rfl (by decide) S10
    rfl rfl rfl (items := [⟨true,addr (a.rows+104),8⟩]) obs10 ?_
  refine nextRun s11 H11 fill ?_ ?_ outside
  · rw [S10,writeUsesStep H10.live];exact rest10
  · rw [S10,writeUsesStep H10.live];exact zero10

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.id,8⟩,
   ⟨false,addr (a.rows+0),8⟩,
   ⟨false,addr (a.rows+48),8⟩,
   ⟨true,addr (a.rows+48),8⟩,
   ⟨false,addr (a.rows+56),8⟩,
   ⟨false,addr (a.rows+104),8⟩,
   ⟨true,addr (a.rows+104),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.id := ha.2.argValues 0 (by simp [argsList])


  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have v1 : s1.regs.get .rax = word m a.id := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,
      show s0.regs.get .rdi = addr a.id from input,BitVec.add_zero]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.idFit
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr a.id,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact input
  let s2 := xorClear s1 .r10
  have S1 : s2 = step (clear .r10) s1 := (clearStep _ _ H1.live).symm
  have H2 : At e s2 6 s2.mem := by
    refine ⟨H1.live,?_,rfl,?_,H1.direction,H1.fp⟩
    · change s1.rip + addr 3 = _
      rw [H1.pc,BitVec.add_assoc];rfl
    · intro g x y z
      have h := H1.regs g x y z
      cases g <;> first | exact (z.2.2 rfl).elim | exact h
  have M2 : s2.mem.read = m := by
    change s1.mem.read = _
    rw [H1.memory];exact funext ha.2.memory
  refine prepend ha H0 bytes (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr a.id,8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := clear .r10) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine row0 ha he H2 (by rw [M2];exact empty ..) v1 rfl (by rw [M2]) (by rw [M2]) _ _ ?_
  intro s13 H13 f13 v13 z13 first
  rw [M2] at first
  refine row1 ha he H13 f13 v13 z13 (nextRow he first (by decide) (by decide))
    (nextRow he first (by decide) (by decide)) _ _ ?_
  intro s24 H24 f24 v24 _ _
  have ptr : s24.regs.get .rdx = addr a.out :=
    (H24.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨s25,S24⟩ : ∃ t, t = step release s24 := ⟨_,rfl⟩
  have H25 : At e s25 90 s25.mem := by
    rw [S24,releaseStep H24.live]
    refine ⟨H24.live,?_,rfl,H24.regs,H24.direction,H24.fp⟩
    change s24.rip + addr 3 = _
    rw [H24.pc,BitVec.add_assoc];rfl
  have f25 : Filled m a 3 s25.mem.read := by
    rw [S24,releaseStep H24.live,ptr,BitVec.add_zero,v24]
    exact f24.next he (by decide) ⟨valueLt m a 2,readLE_write8 s24.mem _ _ he.outFit⟩
      (writeSize_q_unchanged s24.mem _ _ he.outFit)
  have obs24 : accessOf release s24 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,release,Ea.addr,Ea.offset,ptr]
  refine prepend ha H24 (loaded ha f24.frame) (op := release) rfl (by decide) S24
    rfl rfl rfl (items := [⟨true,addr a.out,8⟩]) obs24 ?_
  obtain ⟨s26,S25⟩ : ∃ b, b = step zeroStatus s25 := ⟨_,rfl⟩
  obtain ⟨H26,v26⟩ := zeroed H25 S25
  exact prepend ha H25 (loaded ha f25.frame) (op := zeroStatus) rfl (by decide) S25
    rfl rfl rfl (items := []) rfl (done ha 92 rfl (by decide) s26 H26 0 v26 ⟨f25.finish he,f25.frame⟩)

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
  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := false) (he.idFit) (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 0) (len := 8) (w := false) (he.rowsFit) (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 48) (len := 8) (w := false) (he.rowsFit) (by decide) hp)
  · rw [← hwrite];exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 0 < 3)) (by decide) hp))
  · rw [← hwrite];exact Or.inr (accessInside (off := 56) (len := 8) (w := false) (he.rowsFit) (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 104) (len := 8) (w := false) (he.rowsFit) (by decide) hp)
  · rw [← hwrite];exact Or.inr (Or.inr (accessInside (off := 0) (len := 8) (w := true) (he.wordFit (by decide : 1 < 3)) (by decide) hp))
  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := true) (he.outFit) (by decide) hp)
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
            steps := Nat.le_refl 27 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeGossipStateDone.ControlTrace (machine) controlExecution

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
  let args : Args := ⟨0x20038, 0x30000,0x31000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.id)).set .rsi (addr args.rows)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
      · change ¬(Within 0x20038 8 p ∨ Within 0x30000 112 p); unfold Within; omega
      · change ¬(Within 0x31000 8 p ∨ Within (0x30000+48) 8 p ∨ Within (0x30000+104) 8 p); unfold Within; omega
    · intro p hp
      change Within 0x31000 8 p ∨ Within (0x30000+48) 8 p ∨ Within (0x30000+104) 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_gossip_state_done
