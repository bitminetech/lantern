import LanternReference.NodePoolDrop
import LanternModels.X86_64.lantern_node_pool_dropImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_pool_drop

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePoolDrop Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (a : Args) := 10+8*a.len

abbrev imageBytes := lantern_node_pool_drop.bytes0
private abbrev bodyLen := 58

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private def scale (d : GPR) : Instr := ⟨.imulr .q d (.reg .rax) (some (addr 96)),4⟩
private abbrev plus (d : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg .rdx),3⟩
private abbrev clear : Instr := ⟨.mov .q (.mem {base := some .rax}) (.imm 0),7⟩
private abbrev before (v : Val) : Instr := ⟨.lea .q .rax {base := some .r9,disp := v},4⟩
private abbrev prev : Instr := before 0xffffffffffffffff#64
private abbrev cmpTopic : Instr := ⟨.bin .cmp .q (.mem {base := some .r10}) (.imm 0),4⟩
private abbrev present : Instr := ⟨.jcc .ne 8,2⟩
private abbrev copy : Instr := ⟨.mov .q (.reg .r9) (.reg .rax),3⟩
private abbrev testCount : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
private abbrev back : Instr := ⟨.jcc .ne 0xffffffffffffffe7#64,2⟩
private def publish (d v : GPR) : Instr := ⟨.mov .q (.mem {base := some d}) (.reg v),3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, scale .rax, [0x48, 0x6b, 0xc0, 0x60]),
   (7, plus .rax, [0x48, 0x01, 0xd0]),
   (10, readWord .r8 .rax 16 4, [0x4c, 0x8b, 0x40, 0x10]),
   (14, clear, [0x48, 0xc7, 0x00, 0x00, 0x00, 0x00, 0x00]),
   (21, readWord .r9 .rsi 0 3, [0x4c, 0x8b, 0x0e]),
   (24, prev, [0x49, 0x8d, 0x41, 0xff]),
   (28, scale .r10, [0x4c, 0x6b, 0xd0, 0x60]),
   (32, plus .r10, [0x49, 0x01, 0xd2]),
   (35, cmpTopic, [0x49, 0x83, 0x3a, 0x00]),
   (39, present, [0x75, 0x08]),
   (41, copy, [0x49, 0x89, 0xc1]),
   (44, testCount, [0x4d, 0x85, 0xc9]),
   (47, back, [0x75, 0xe7]),
   (49, publish .rsi .r9, [0x4c, 0x89, 0x0e]),
   (52, publish .rcx .r8, [0x4c, 0x89, 0x01]),
   (55, zeroStatus, [0x31, 0xc0]),
   (57, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .r11 → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r11 → (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10) → t.regs.get g = s.regs.get g)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r11 ∧ (g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10) := by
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




private theorem branchStep {s : Cpu} {off dst len : Nat} {d : Val} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dst) = true) (hd : addr off + addr len + d = addr dst) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c d, len⟩ s =
      { s with rip := e.base + addr (if take then dst else off + len) } := by
  have hdest : s.rip + addr len + d = e.base + addr dst := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), hd]
  rw [step_jcc c d h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest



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



private theorem neq (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq]
  bv_omega




private theorem testNE (s : Cpu) (r : GPR) :
    Cc.ne.eval (tested s r).flags = decide (s.regs.get r ≠ 0) := by
  change (!Cc.e.eval (tested s r).flags) = _
  rw [testFlag]
  by_cases h : s.regs.get r = 0 <;> simp [h]

variable {e : Env} {m : Memory} {a : Args}


private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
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

private theorem mulrax {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (scale .rax) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax * addr 96 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,scale,step_imulr .q .rax _ (some (addr 96)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | exact (hg rfl).elim | rfl

private theorem mulr10 {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (scale .r10) s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .rax * addr 96 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,scale,step_imulr .q .r10 _ (some (addr 96)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g x y z
    cases g <;> first | exact (z.2.2 rfl).elim | rfl
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | exact (hg rfl).elim | rfl

private theorem step2 (s : Cpu) (h : Live s) (d : GPR) :
    step (plus d) s = next {put s d (s.regs.get d + s.regs.get .rdx) with flags := Flags.add .q (s.regs.get d) (s.regs.get .rdx) s.flags} 3 := by
  simp [step,publish,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step4 (s : Cpu) (h : Live s)  :
    step clear s = (s.writeMem .q (s.regs.get .rax) 0).setRip (s.rip + addr 7) := by
  simp [step,publish,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step6 (s : Cpu) (h : Live s) (v : Val) :
    step (before v) s = next (put s .rax (s.regs.get .r9 + v)) 4 := by
  simp [step,publish,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step9 (s : Cpu) (h : Live s)  :
    step cmpTopic s = next {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .r10)) 0 s.flags} 4 := by
  simp [step,publish,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step11 (s : Cpu) (h : Live s)  :
    step copy s = next (put s .r9 (s.regs.get .rax)) 3 := by
  simp [step,publish,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step14 (s : Cpu) (h : Live s) (d v : GPR) :
    step (publish d v) s = (s.writeMem .q (s.regs.get d) (s.regs.get v)).setRip (s.rip + addr 3) := by
  simp [step,publish,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private def probe (e : Env) (_ : Nat) : Log := [(e.base+addr 24,prev),
   (e.base+addr 28,scale .r10),
   (e.base+addr 32,plus .r10),
   (e.base+addr 35,cmpTopic),
   (e.base+addr 39,present)]
private def again (e : Env) : Log := [(e.base+addr 41,copy),
   (e.base+addr 44,testCount),
   (e.base+addr 47,back)]
private def stop (e : Env) : Log := [(e.base+addr 49,publish .rsi .r9),
   (e.base+addr 52,publish .rcx .r8),
   (e.base+addr 55,zeroStatus),
   (e.base+addr 57,returnInstr)]
private def loopLog (e : Env) (m : Memory) (a : Args) := scan m a (probe e) (again e) (stop e)
private def trace (e : Env) (m : Memory) (a : Args) : Log :=
  [(e.base+addr 0,readWord .rax .rdi 0 3),
   (e.base+addr 3,scale .rax),
   (e.base+addr 7,plus .rax),
   (e.base+addr 10,readWord .r8 .rax 16 4),
   (e.base+addr 14,clear),
   (e.base+addr 21,readWord .r9 .rsi 0 3)] ++ loopLog e m a a.len
private def tailData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.count,8⟩,⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]
private def loopData (e : Env) (m : Memory) (a : Args) :=
  scan m a (fun j => [DataAccess.mk false (addr (row a j)) 8]) [] (tailData e a)
private def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.index,8⟩ :: ⟨false,addr (row a a.pos+16),8⟩ ::
  ⟨true,addr (row a a.pos),8⟩ :: ⟨false,addr a.count,8⟩ :: loopData e m a a.len

private theorem finish (ha : admitted e m a) (he : Entry m a) {s14 : Cpu} {mem : Mem}
    (H14 : At e s14 49 mem) (hc : Cleared m a mem.read)
    (id : s14.regs.get .r8 = addr (data m a)) (count : s14.regs.get .r9 = addr (kept m a a.len)) :
    Runs e m a s14 (stop e) (tailData e a) := by
  have p14 : s14.regs.get .rsi = addr a.count :=
    (H14.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s15,S14⟩ : ∃ b, b = step (publish .rsi .r9) s14 := ⟨_,rfl⟩
  have H15 : At e s15 52 s15.mem := by
    rw [S14,step14 _ H14.live]
    refine ⟨H14.live,?_,rfl,H14.regs,H14.direction,H14.fp⟩
    change s14.rip + addr 3 = _
    rw [H14.pc,BitVec.add_assoc];rfl
  have f15 : Filled m a 2 s15.mem.read := by
    have w : s15.mem = mem.writeSize .q (addr a.count) (addr (value m a 1)) := by
      rw [S14,step14 _ H14.live,p14,count,← H14.memory];rfl
    rw [w]
    exact hc.first.next he (by decide)
      ⟨valueLt he 1,(readLE_write8 mem _ _ he.countFit).trans
        (show (addr (value m a 1)).toNat = value m a 1 by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt he 1)])⟩
      (writeSize_q_unchanged mem _ _ he.countFit)
  have obs14 : accessOf (publish .rsi .r9) s14 = [⟨true,addr a.count,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,p14]
  have p15 : s15.regs.get .rcx = addr a.out :=
    (H15.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  have id15 : s15.regs.get .r8 = addr (value m a 2) := by rw [S14,step14 _ H14.live];exact id
  obtain ⟨s16,S15⟩ : ∃ b, b = step (publish .rcx .r8) s15 := ⟨_,rfl⟩
  have H16 : At e s16 55 s16.mem := by
    rw [S15,step14 _ H15.live]
    refine ⟨H15.live,?_,rfl,H15.regs,H15.direction,H15.fp⟩
    change s15.rip + addr 3 = _
    rw [H15.pc,BitVec.add_assoc];rfl
  have f16 : Filled m a 3 s16.mem.read := by
    rw [S15,step14 _ H15.live,p15,id15]
    exact f15.next he (by decide)
      ⟨valueLt he 2,(readLE_write8 s15.mem _ _ he.outFit).trans
        (show (addr (value m a 2)).toNat = value m a 2 by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt he 2)])⟩
      (writeSize_q_unchanged s15.mem _ _ he.outFit)
  have obs15 : accessOf (publish .rcx .r8) s15 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,p15]
  have bytes : bytesLoaded imageBytes e.base mem := loaded ha hc.first.frame
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := publish .rsi .r9) rfl (by decide) S14
    rfl rfl rfl (items := [⟨true,addr a.count,8⟩]) obs14 ?_
  refine prepend ha H15 (loaded ha f15.frame) (op := publish .rcx .r8) rfl (by decide) S15
    rfl rfl rfl (items := [⟨true,addr a.out,8⟩]) obs15 ?_
  obtain ⟨s17,S16⟩ : ∃ b, b = step zeroStatus s16 := ⟨_,rfl⟩
  obtain ⟨H17,v17⟩ := zeroed H16 S16
  exact prepend ha H16 (loaded ha f16.frame) (op := zeroStatus) rfl (by decide) S16
    rfl rfl rfl (items := []) rfl (done ha 57 rfl (by decide) s17 H17 0 v17 ⟨f16.finish he,f16.frame⟩)

private theorem prevStep {s t : Cpu} {mem : Mem} (h : At e s 24 mem) (v : Val)
    (eq : t = step (before v) s) :
    At e t 28 mem ∧ t.regs.get .rax = s.regs.get .r9 + v ∧
      ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  rw [eq,step6 _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _
    exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)
  · intro g hg;exact Regs.get_set_ne _ _ _ _ (Ne.symm hg)

private theorem addAddr (a : Args) (j : Nat) :
    addr j * addr 96 + addr a.rows = addr (row a j) := by
  unfold row addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm]

private theorem walk (ha : admitted e m a) (he : Entry m a) {s6 : Cpu} {mem : Mem}
    (j : Nat) (hj : j < a.len) (H6 : At e s6 24 mem) (hc : Cleared m a mem.read)
    (id : s6.regs.get .r8 = addr (data m a)) (count : s6.regs.get .r9 = addr (j+1))
    (answer : kept m a a.len = kept m a (j+1)) :
    Runs e m a s6 (loopLog e m a (j+1)) (loopData e m a (j+1)) := by
  induction j using Nat.strongRecOn generalizing s6 with
  | ind j ih =>
  rw [loopLog,loopData,scan,scan]
  have bytes : bytesLoaded imageBytes e.base mem := loaded ha hc.first.frame
  obtain ⟨s7,S6⟩ : ∃ b, b = step prev s6 := ⟨_,rfl⟩
  obtain ⟨H7,v7,k7⟩ := prevStep H6 0xffffffffffffffff#64 S6
  have pos : s7.regs.get .rax = addr j := by
    rw [v7,count]
    unfold addr
    rw [BitVec.ofNat_add,BitVec.add_assoc,show (BitVec.ofNat 64 1 + 0xffffffffffffffff#64) = 0#64 by decide,BitVec.add_zero]
  obtain ⟨s8,S7⟩ : ∃ b, b = step (scale .r10) s7 := ⟨_,rfl⟩
  obtain ⟨H8,v8,k8⟩ := mulr10 H7 S7
  have base : s8.regs.get .rdx = addr a.rows :=
    (H8.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨s9,S8⟩ : ∃ b, b = step (plus .r10) s8 := ⟨_,rfl⟩
  have H9 : At e s9 35 mem := by
    rw [S8,step2 _ H8.live]
    refine H8.same (len := 3) H8.live rfl rfl ?_ rfl rfl
    intro g _ _ z
    exact Regs.get_set_ne _ _ _ _ (Ne.symm z.2.2)
  have ptr : s9.regs.get .r10 = addr (row a j) := by
    rw [S8,step2 _ H8.live]
    change s8.regs.get .r10 + s8.regs.get .rdx = _
    rw [v8,pos,base,addAddr]
  have obs9 : accessOf cmpTopic s9 = [⟨false,addr (row a j),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,cmpTopic,Ea.addr,Ea.offset,ptr]
  obtain ⟨s10,S9⟩ : ∃ b, b = step cmpTopic s9 := ⟨_,rfl⟩
  have H10 : At e s10 39 mem := by
    rw [S9,step9 _ H9.live]
    exact H9.same (len := 4) H9.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have k10 (r : GPR) (hr : r ≠ .r10) : s10.regs.get r = s7.regs.get r := by
    rw [S9,step9 _ H9.live,S8,step2 _ H8.live]
    exact (Regs.get_set_ne _ _ _ _ (Ne.symm hr)).trans (k8 _ hr)
  have id10 : s10.regs.get .r8 = addr (data m a) := by rw [k10 _ (by decide),k7 _ (by decide),id]
  have flag : Cc.ne.eval s10.flags = decide (topic m a j ≠ 0) := by
    have lt : topic m a j < 2^64 := by rw [← hc.read he hj];exact SeenSize.u64At_lt _ _
    have eq : addr (topic m a j) = 0 ↔ topic m a j = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];rfl
    rw [S9,step9 _ H9.live,ptr]
    change Cc.ne.eval (Flags.sub .q (s9.mem.readSize .q (addr (row a j))) 0 s9.flags) = _
    rw [H9.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) (he.fit hj),hc.read he hj,neq]
    exact decide_eq_decide.mpr (not_congr eq)
  have br := branchStep (len := 2) (off := 39) (d := 8) (dst := 49) .ne e H10.pc H10.live
    (bytesLoaded_canonical_at bytes 49 (by rw [bodySize];decide)) rfl _ flag
  have result : kept m a a.len = if topic m a j = 0 then kept m a j else j+1 := by
    rw [answer];exact trim.eq_2 _ _
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := prev) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := scale .r10) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := plus .r10) rfl (by decide) S8
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := cmpTopic) rfl (by decide) S9
    rfl rfl rfl (items := [⟨false,addr (row a j),8⟩]) obs9 ?_
  change Runs e m a s10 ((e.base+addr 39,present) ::
    (if topic m a j = 0 then again e ++ loopLog e m a j else stop e))
    (if topic m a j = 0 then loopData e m a j else tailData e a)
  by_cases z : topic m a j = 0
  · rw [ite_eq_left z] at result
    rw [ite_eq_left z,ite_eq_left z]
    rw [decide_eq_false (show ¬(topic m a j ≠ 0) from fun h => h z),ite_eq_right Bool.false_ne_true] at br
    let s11 := {s10 with rip := e.base + addr 41}
    have S10 : s11 = step present s10 := br.symm
    have H11 : At e s11 41 mem := ⟨H10.live,rfl,H10.memory,H10.regs,H10.direction,H10.fp⟩
    obtain ⟨s12,S11⟩ : ∃ b, b = step copy s11 := ⟨_,rfl⟩
    have H12 : At e s12 44 mem := by
      rw [S11,step11 _ H11.live]
      refine H11.same (len := 3) H11.live rfl rfl ?_ rfl rfl
      intro g _ _ ne
      exact Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.1)
    have v12 : s12.regs.get .r9 = addr j := by
      rw [S11,step11 _ H11.live]
      exact (k10 _ (by decide)).trans pos
    have id12 : s12.regs.get .r8 = addr (data m a) := by rw [S11,step11 _ H11.live];exact id10
    let s13 := tested s12 .r9
    have S12 : s13 = step testCount s12 := (doTest s12 .r9 H12.live).symm
    have H13 : At e s13 47 mem := H12.same (len := 3) H12.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
    have flag13 : Cc.ne.eval s13.flags = decide (j ≠ 0) := by
      have lt := Nat.lt_trans hj he.bound
      have eq : addr j = 0 ↔ j = 0 := by rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];rfl
      unfold s13
      rw [testNE,v12]
      exact decide_eq_decide.mpr (not_congr eq)
    have br13 := branchStep (len := 2) (off := 47) (d := 0xffffffffffffffe7#64) (dst := 24) .ne e H13.pc H13.live
      (bytesLoaded_canonical_at bytes 24 (by rw [bodySize];decide)) (by decide) _ flag13
    refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := present) rfl (by decide) S10
      rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := copy) rfl (by decide) S11
      rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := testCount) rfl (by decide) S12
      rfl rfl rfl (items := []) rfl ?_
    cases j with
    | zero =>
      rw [decide_eq_false (show ¬ ((0 : Nat) ≠ 0) from fun h => h rfl),ite_eq_right Bool.false_ne_true] at br13
      let t := {s13 with rip := e.base + addr 49}
      have S13 : t = step back s13 := br13.symm
      have h : At e t 49 mem := ⟨H13.live,rfl,H13.memory,H13.regs,H13.direction,H13.fp⟩
      refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := back) rfl (by decide) S13
        rfl rfl rfl (items := []) rfl ?_
      exact finish ha he h hc id12 (by rw [result];exact v12)
    | succ k =>
      rw [decide_eq_true (Nat.succ_ne_zero k),ite_eq_left rfl] at br13
      let t := {s13 with rip := e.base + addr 24}
      have S13 : t = step back s13 := br13.symm
      have h : At e t 24 mem := ⟨H13.live,rfl,H13.memory,H13.regs,H13.direction,H13.fp⟩
      refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := back) rfl (by decide) S13
        rfl rfl rfl (items := []) rfl ?_
      exact ih k (by omega) (by omega) h id12 v12 result
  · rw [ite_eq_right z] at result
    rw [ite_eq_right z,ite_eq_right z]
    rw [decide_eq_true z,ite_eq_left rfl] at br
    let t := {s10 with rip := e.base + addr 49}
    have S10 : t = step present s10 := br.symm
    have h : At e t 49 mem := ⟨H10.live,rfl,H10.memory,H10.regs,H10.direction,H10.fp⟩
    refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := present) rfl (by decide) S10
      rfl rfl rfl (items := []) rfl ?_
    refine finish ha he h hc id10 ?_
    change s10.regs.get .r9 = _
    rw [k10 _ (by decide),k7 _ (by decide),count,result]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.index := ha.2.argValues 0 (by simp [argsList])



  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have v1 : s1.regs.get .rax = addr a.pos := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,
      show s0.regs.get .rdi = addr a.index from input,BitVec.add_zero,← he.selected]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.indexFit
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr a.index,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact input
  obtain ⟨s2,S1⟩ : ∃ b, b = step (scale .rax) s1 := ⟨_,rfl⟩
  obtain ⟨H2,v2,_⟩ := mulrax H1 S1
  have base : s2.regs.get .rdx = addr a.rows :=
    (H2.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨s3,S2⟩ : ∃ b, b = step (plus .rax) s2 := ⟨_,rfl⟩
  have H3 : At e s3 10 e.cpu.mem := by
    rw [S2,step2 _ H2.live]
    refine H2.same (len := 3) H2.live rfl rfl ?_ rfl rfl
    intro g x _ _
    exact Regs.get_set_ne _ _ _ _ (Ne.symm x)
  have ptr : s3.regs.get .rax = addr (row a a.pos) := by
    rw [S2,step2 _ H2.live]
    change s2.regs.get .rax + s2.regs.get .rdx = _
    rw [v2,v1,base,addAddr]
  obtain ⟨s4,S3⟩ : ∃ b, b = step (readWord .r8 .rax 16 4) s3 := ⟨_,rfl⟩
  have H4 : At e s4 14 e.cpu.mem := by
    rw [S3,readStep H3.live]
    refine H3.same (len := 4) H3.live rfl rfl ?_ rfl rfl
    intro g _ _ z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have value : s4.regs.get .r8 = addr (data m a) := by
    rw [S3,readStep H3.live,Cpu.setRip_regs,setReg_q_same,ptr,← BitVec.ofNat_add,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.dataFit
  have obs3 : accessOf (readWord .r8 .rax 16 4) s3 = [⟨false,addr (row a a.pos+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr,← BitVec.ofNat_add]
  have p4 : s4.regs.get .rax = addr (row a a.pos) := by rw [S3,readStep H3.live];exact ptr
  have obs4 : accessOf clear s4 = [⟨true,addr (row a a.pos),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,clear,Ea.addr,Ea.offset,p4]
  obtain ⟨s5,S4⟩ : ∃ b, b = step clear s4 := ⟨_,rfl⟩
  have H5 : At e s5 21 s5.mem := by
    rw [S4,step4 _ H4.live]
    refine ⟨H4.live,?_,rfl,H4.regs,H4.direction,H4.fp⟩
    change s4.rip + addr 7 = _
    rw [H4.pc,BitVec.add_assoc];rfl
  have hc : Cleared m a s5.mem.read := by
    have w : s5.mem = e.cpu.mem.writeSize .q (addr (row a a.pos)) 0 := by
      rw [S4,step4 _ H4.live,p4,← H4.memory];rfl
    have eq : e.cpu.mem.read = m := funext ha.2.memory
    have outside : ∀ p, ¬Within (row a a.pos) 8 p → s5.mem.read p = m p := by
      rw [w,← eq];exact writeSize_q_unchanged _ _ _ (he.fit he.valid)
    refine ⟨(empty ..).next he (by decide) ?_ outside,outside⟩
    rw [w]
    exact ⟨valueLt he 0,readLE_write8 e.cpu.mem _ 0 (he.fit he.valid)⟩
  have p5 : s5.regs.get .rsi = addr a.count :=
    (H5.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  have obs5 : accessOf (readWord .r9 .rsi 0 3) s5 = [⟨false,addr a.count,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,p5]
  obtain ⟨s6,S5⟩ : ∃ b, b = step (readWord .r9 .rsi 0 3) s5 := ⟨_,rfl⟩
  have H6 : At e s6 24 s5.mem := by
    rw [S5,readStep H5.live]
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g _ _ z
    cases g <;> first | exact (z.2.1 rfl).elim | rfl
  have count : s6.regs.get .r9 = addr a.len := by
    rw [S5,readStep H5.live,Cpu.setRip_regs,setReg_q_same,p5,BitVec.add_zero,
      readSize_q_eq_ofNat_u64At s5.mem s5.mem.read _ (fun _ => rfl) he.countFit,hc.length he]
  have id : s6.regs.get .r8 = addr (data m a) := by
    rw [S5,readStep H5.live,S4,step4 _ H4.live];exact value
  refine prepend ha H0 (H0.memory.symm ▸ bytes) (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr a.index,8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := scale .rax) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := plus .rax) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := readWord .r8 .rax 16 4) rfl (by decide) S3
    rfl rfl rfl (items := [⟨false,addr (row a a.pos+16),8⟩]) obs3 ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := clear) rfl (by decide) S4
    rfl rfl rfl (items := [⟨true,addr (row a a.pos),8⟩]) obs4 ?_
  refine prepend ha H5 (loaded ha hc.first.frame) (op := readWord .r9 .rsi 0 3) rfl (by decide) S5
    rfl rfl rfl (items := [⟨false,addr a.count,8⟩]) obs5 ?_
  change Runs e m a s6 (loopLog e m a a.len) (loopData e m a a.len)
  have := he.valid
  obtain ⟨j,ej⟩ : ∃ j, a.len = j+1 := ⟨a.len-1,by omega⟩
  rw [ej] at count ⊢
  exact walk ha he j (by omega) H6 hc id count (by rw [ej])

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  have tail : x ∈ loopData e m a a.len →
      (∃ j < a.len, x = ⟨false,addr (row a j),8⟩) ∨ x ∈ tailData e a := by
    suffices ∀ n ≤ a.len, x ∈ loopData e m a n →
        (∃ j < a.len, x = ⟨false,addr (row a j),8⟩) ∨ x ∈ tailData e a from this _ (Nat.le_refl _)
    intro n
    induction n with
    | zero => exact fun _ h => .inr h
    | succ j ih =>
      intro lt h
      rw [loopData,scan,List.mem_append,List.mem_singleton] at h
      rcases h with h|h
      · exact .inl ⟨j,lt,h⟩
      split at h
      · exact ih (by omega) h
      · exact .inr h
  simp only [accesses,List.mem_cons] at hraw
  rcases hraw with rfl|rfl|rfl|rfl|h
  · rw [← hwrite];exact .inl (accessInside (off := 0) (len := 8) (w := false) he.indexFit (by decide) hp)
  · rw [← hwrite];exact allowData he (accessInside (off := 0) (len := 8) (w := false) he.dataFit (by decide) hp)
  · rw [← hwrite];exact .inl (accessInside (off := 0) (len := 8) (w := true) (he.fit he.valid) (by decide) hp)
  · rw [← hwrite];exact .inr (.inl (accessInside (off := 0) (len := 8) (w := false) he.countFit (by decide) hp))
  rcases tail h with ⟨j,hj,rfl⟩|h
  · rw [← hwrite];exact allowRead hj (accessInside (off := 0) (len := 8) (w := false) (he.fit hj) (by decide) hp)
  simp only [tailData,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rw [← hwrite];exact .inr (.inl (accessInside (off := 0) (len := 8) (w := true) he.countFit (by decide) hp))
  · rw [← hwrite];exact .inr (.inr (accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp))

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


private theorem limit (e : Env) (m : Memory) (a : Args) : (trace e m a).length ≤ stepBound m a := by
  have b (n : Nat) : (loopLog e m a n).length ≤ 4+8*n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [loopLog,scan,List.length_append,show (probe e j).length = 5 by rfl]
      split
      · rw [List.length_append,show (again e).length = 3 by rfl]
        unfold loopLog at ih;omega
      · rw [show (stop e).length = 4 by rfl];omega
  have := b a.len
  simp only [trace,List.length_append,List.length_cons,List.length_nil,stepBound];omega

private theorem sameTrace {e₁ e₂ : Env} {m₁ m₂ : Memory} (he : Entry m₁ a)
    (hpub : SamePublic e₁ e₂)
    (same : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a := by
  have hp : probe e₁ = probe e₂ := by funext j;simp only [probe,hpub.1]
  have ha : again e₁ = again e₂ := by simp only [again,hpub.1]
  have hs : stop e₁ = stop e₂ := by simp only [stop,hpub.1]
  unfold trace loopLog
  rw [hp,ha,hs,scanEq he same _ _ _ (Nat.le_refl a.len)]
  simp only [hpub.1]

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e m a), ⟨trace e m a, hr, hcl, rfl⟩⟩, ?_⟩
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
            steps := limit e m a }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub same hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ m₁ a = accesses e₂ m₂ a := by
    unfold accesses loopData tailData
    rw [hpub.2.2.2.2.2.1,scanEq he₁ same _ _ _ (Nat.le_refl a.len)]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩
  · rfl
  · exact congrArg List.length (sameTrace he₁ hpub same)

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodePoolDrop.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub same hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  rw [sameTrace he₁ hpub same]


set_option maxHeartbeats 7000000 in

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038,0x20040,0x30000,0x31000,0,1⟩
  let mem : Mem := { bytes := (0x20040,1) :: (mkCodeMem base imageBytes).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.index)).set .rsi (addr args.count)).set .rdx (addr args.rows)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20040 8 p ∨ Within 0x30000 96 p); unfold Within; omega
      · change ¬(Within 0x30000 8 p ∨ Within 0x20040 8 p ∨ Within 0x31000 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p ∨ Within 0x20040 8 p ∨ Within 0x31000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_pool_drop
