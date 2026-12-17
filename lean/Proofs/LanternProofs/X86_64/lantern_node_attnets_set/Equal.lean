import LanternProofs.X86_64.AppLineIp4.Ops
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternReference.NodeAttnetsSet
import LanternModels.X86_64.lantern_node_attnets_setImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_attnets_set

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeAttnetsSet Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 900000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 11

abbrev imageBytes := lantern_node_attnets_set.bytes0
private abbrev bodyLen := 35

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def w0 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax),3⟩
open Lantern.Proofs.X86_64.lantern_db_size (put next movImmStep)

private def w1 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8),3⟩
private abbrev i6 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
private abbrev i9 : Instr := ⟨.jcc .e 15,2⟩
private abbrev i14 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1),4⟩
private abbrev i18 : Instr := ⟨.jcc .e 9,2⟩
private abbrev i29 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,readWord .rax .rdi 0 3,[0x48,0x8b,0x7]),
   (3,readWord .rcx .rsi 0 3,[0x48,0x8b,0xe]),
   (6,i6,[0x48,0x39,0xc8]),
   (9,i9,[0x74,0xf]),
   (11,readWord .r8 .rdx 0 3,[0x4c,0x8b,0x2]),
   (14,i14,[0x49,0x83,0xc0,0x1]),
   (18,i18,[0x74,0x9]),
   (20,w0,[0x48,0x89,0x6]),
   (23,w1,[0x4c,0x89,0x2]),
   (26,zeroStatus,[0x31,0xc0]),
   (28,returnInstr,[0xc3]),
   (29,i29,[0xb8,0x4,0x0,0x0,0x0]),
   (34,returnInstr,[0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → t.regs.get g = s.regs.get g)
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
    (machine).returned e f ∧ Post m a (f.regs.get .rax).toNat f.mem.read ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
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
    (ok : Post m a status.toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.frame _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.frame) p.pc op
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


private theorem w0Step {s : Cpu} (h : s.ms = none) :
    step w0 s = (s.writeMem .q (s.regs.get .rsi + addr 0) (s.regs.get .rax)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl



private theorem w1Step {s : Cpu} (h : s.ms = none) :
    step w1 s = (s.writeMem .q (s.regs.get .rdx + addr 0) (s.regs.get .r8)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl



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


private theorem eqTest (x y : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

private theorem step6 (s : Cpu) (h : Live s) :
    step i6 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl


private theorem step14 (s : Cpu) (h : Live s) :
    step i14 s = next {put s .r8 ((s.regs.get .r8) + 1) with flags := Flags.add .q (s.regs.get .r8) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl


private theorem incEq (x : Val) (f : Flags) :
    Cc.eval .e (Flags.add .q x 1 f) = decide (x+1 = 0) := by
  simp only [Cc.eval,Flags.add,Flags.addResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  <;> bv_omega

variable {e : Env} {m : Memory} {a : Args}

private def trace (e : Env) : Path → Log
  | .same => [(e.base+addr 0,readWord .rax .rdi 0 3),
      (e.base+addr 3,readWord .rcx .rsi 0 3),
      (e.base+addr 6,i6),
      (e.base+addr 9,i9),
      (e.base+addr 26,zeroStatus),
      (e.base+addr 28,returnInstr)]
  | .full => [(e.base+addr 0,readWord .rax .rdi 0 3),
      (e.base+addr 3,readWord .rcx .rsi 0 3),
      (e.base+addr 6,i6),
      (e.base+addr 9,i9),
      (e.base+addr 11,readWord .r8 .rdx 0 3),
      (e.base+addr 14,i14),
      (e.base+addr 18,i18),
      (e.base+addr 29,i29),
      (e.base+addr 34,returnInstr)]
  | .update => [(e.base+addr 0,readWord .rax .rdi 0 3),
      (e.base+addr 3,readWord .rcx .rsi 0 3),
      (e.base+addr 6,i6),
      (e.base+addr 9,i9),
      (e.base+addr 11,readWord .r8 .rdx 0 3),
      (e.base+addr 14,i14),
      (e.base+addr 18,i18),
      (e.base+addr 20,w0),
      (e.base+addr 23,w1),
      (e.base+addr 26,zeroStatus),
      (e.base+addr 28,returnInstr)]

private def accesses (e : Env) (a : Args) : Path → List DataAccess
  | .same => [⟨false,addr a.requested,8⟩,
      ⟨false,addr a.current,8⟩,
      ⟨false,e.cpu.regs.get .rsp,8⟩]
  | .full => [⟨false,addr a.requested,8⟩,
      ⟨false,addr a.current,8⟩,
      ⟨false,addr a.seq,8⟩,
      ⟨false,e.cpu.regs.get .rsp,8⟩]
  | .update => [⟨false,addr a.requested,8⟩,
      ⟨false,addr a.current,8⟩,
      ⟨false,addr a.seq,8⟩,
      ⟨true,addr a.current,8⟩,
      ⟨true,addr a.seq,8⟩,
      ⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem success {s : Cpu} {mem : Mem} (ha : admitted e m a) (h : At e s 26 mem)
    (post : Post m a 0 mem.read) :
    Runs e m a s [(e.base+addr 26,zeroStatus),(e.base+addr 28,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨t,st⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨ht,v⟩ := zeroed h st
  exact prepend ha h (h.memory.symm ▸ loaded ha post.frame) (op := zeroStatus) rfl (by decide) st
    rfl rfl rfl (items := []) rfl (done ha 28 rfl (by decide) t ht 0 v post)

private theorem failure {s : Cpu} {mem : Mem} (ha : admitted e m a) (h : At e s 29 mem)
    (post : Post m a 4 mem.read) :
    Runs e m a s [(e.base+addr 29,i29),(e.base+addr 34,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  let t := next (put s .rax 4) 5
  have st : t = step i29 s := (movImmStep s .rax 4 h.live).symm
  have ht : At e t 34 mem := by
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g x _ _
    cases g <;> first | rfl | exact (x rfl).elim
  exact prepend ha h (h.memory.symm ▸ loaded ha post.frame) (op := i29) rfl (by decide) st
    rfl rfl rfl (items := []) rfl (done ha 34 rfl (by decide) t ht 4 rfl post)

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e (route m a)) (accesses e a (route m a)) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩

  have arg0 : e.cpu.regs.get .rdi = addr a.requested := ha.2.argValues 0 (by simp [argsList])
  have read0 : s0.regs.get .rdi + addr 0 = addr a.requested := by
    rw [h0.regs _ (by decide) (by decide) (by decide),arg0,← BitVec.ofNat_add];rfl
  obtain ⟨s3,eq3⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have h3 : At e s3 3 e.cpu.mem := by
    rw [eq3,readStep h0.live]
    refine h0.same (len := 3) h0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim
  have v3 : s3.regs.get .rax = addr (u64At m a.requested) := by
    rw [eq3,readStep h0.live,Cpu.setRip_regs,setReg_q_same,read0,h0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.requestFit
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr a.requested,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (h0.regs _ (by decide) (by decide) (by decide)).trans arg0
  have arg3 : e.cpu.regs.get .rsi = addr a.current := ha.2.argValues 1 (by simp [argsList])
  have read3 : s3.regs.get .rsi + addr 0 = addr a.current := by
    rw [h3.regs _ (by decide) (by decide) (by decide),arg3,← BitVec.ofNat_add];rfl
  obtain ⟨s6,eq6⟩ : ∃ b, b = step (readWord .rcx .rsi 0 3) s3 := ⟨_,rfl⟩
  have h6 : At e s6 6 e.cpu.mem := by
    rw [eq6,readStep h3.live]
    refine h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (y rfl).elim
  have v6 : s6.regs.get .rcx = addr (u64At m a.current) := by
    rw [eq6,readStep h3.live,Cpu.setRip_regs,setReg_q_same,read3,h3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.currentFit
  have obs3 : accessOf (readWord .rcx .rsi 0 3) s3 = [⟨false,addr a.current,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (h3.regs _ (by decide) (by decide) (by decide)).trans arg3
  have want6 : s6.regs.get .rax = wanted m a := by
    rw [eq6,readStep h3.live];exact v3
  let s9 := next {s6 with flags := Flags.sub .q (s6.regs.get .rax) (s6.regs.get .rcx) s6.flags} 3
  have eq9 : s9 = step i6 s6 := (step6 _ h6.live).symm
  have h9 : At e s9 9 e.cpu.mem := h6.same (len := 3) h6.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag9 : Cc.eval .e s9.flags = decide (wanted m a = old m a) := by
    change Cc.eval .e (Flags.sub .q (s6.regs.get .rax) (s6.regs.get .rcx) s6.flags) = _
    rw [eqTest,want6,v6];rfl
  have br9 := branchStep (len := 2) (off := 9) (d := 15) (dst := 26) .e e h9.pc h9.live
    (bytesLoaded_canonical_at bytes 26 (by rw [bodySize];decide)) rfl _ flag9
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  by_cases eq : wanted m a = old m a
  · have path : route m a = .same := ite_eq_left eq
    rw [path]
    rw [decide_eq_true eq,ite_eq_left rfl] at br9
    let s26 := {s9 with rip := e.base + addr 26}
    have eq26 : s26 = step i9 s9 := br9.symm
    have h26 : At e s26 26 e.cpu.mem := ⟨h9.live,rfl,h9.memory,h9.regs,h9.direction,h9.fp⟩
    refine prepend ha h0 (h0.memory.symm ▸ bytes) (op := readWord .rax .rdi 0 3) rfl (by decide) eq3
      rfl rfl rfl (items := [⟨false,addr a.requested,8⟩]) obs0 ?_
    refine prepend ha h3 (h3.memory.symm ▸ bytes) (op := readWord .rcx .rsi 0 3) rfl (by decide) eq6
      rfl rfl rfl (items := [⟨false,addr a.current,8⟩]) obs3 ?_
    refine prepend ha h6 (h6.memory.symm ▸ bytes) (op := i6) rfl (by decide) eq9
      rfl rfl rfl (items := []) rfl ?_
    refine prepend ha h9 (h9.memory.symm ▸ bytes) (op := i9) rfl (by decide) eq26
      rfl rfl rfl (items := []) rfl ?_
    apply success ha h26
    rw [mem]; exact noWrite path (by decide)
  rw [decide_eq_false eq,ite_eq_right Bool.false_ne_true] at br9
  let s11 := {s9 with rip := e.base + addr 11}
  have eq11 : s11 = step i9 s9 := br9.symm
  have h11 : At e s11 11 e.cpu.mem := ⟨h9.live,rfl,h9.memory,h9.regs,h9.direction,h9.fp⟩
  have arg11 : e.cpu.regs.get .rdx = addr a.seq := ha.2.argValues 2 (by simp [argsList])
  have read11 : s11.regs.get .rdx + addr 0 = addr a.seq := by
    rw [h11.regs _ (by decide) (by decide) (by decide),arg11,← BitVec.ofNat_add];rfl
  obtain ⟨s14,eq14⟩ : ∃ b, b = step (readWord .r8 .rdx 0 3) s11 := ⟨_,rfl⟩
  have h14 : At e s14 14 e.cpu.mem := by
    rw [eq14,readStep h11.live]
    refine h11.same (len := 3) h11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (z rfl).elim
  have v14 : s14.regs.get .r8 = addr (u64At m a.seq) := by
    rw [eq14,readStep h11.live,Cpu.setRip_regs,setReg_q_same,read11,h11.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.seqFit
  have obs11 : accessOf (readWord .r8 .rdx 0 3) s11 = [⟨false,addr a.seq,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (h11.regs _ (by decide) (by decide) (by decide)).trans arg11
  let s18 := next {put s14 .r8 (s14.regs.get .r8 + 1) with flags := Flags.add .q (s14.regs.get .r8) 1 s14.flags} 4
  have eq18 : s18 = step i14 s14 := (step14 _ h14.live).symm
  have h18 : At e s18 18 e.cpu.mem := by
    refine h14.same (len := 4) h14.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (z rfl).elim
  have flag18 : Cc.eval .e s18.flags = decide (bumped m a = 0) := by
    change Cc.eval .e (Flags.add .q (s14.regs.get .r8) 1 s14.flags) = _
    rw [incEq,v14];rfl
  have br18 := branchStep (len := 2) (off := 18) (d := 9) (dst := 29) .e e h18.pc h18.live
    (bytesLoaded_canonical_at bytes 29 (by rw [bodySize];decide)) rfl _ flag18
  by_cases z : bumped m a = 0
  · have path : route m a = .full := by rw [route,ite_eq_right eq,ite_eq_left z]
    rw [path]
    rw [decide_eq_true z,ite_eq_left rfl] at br18
    let s29 := {s18 with rip := e.base + addr 29}
    have eq29 : s29 = step i18 s18 := br18.symm
    have h29 : At e s29 29 e.cpu.mem := ⟨h18.live,rfl,h18.memory,h18.regs,h18.direction,h18.fp⟩
    refine prepend ha h0 (h0.memory.symm ▸ bytes) (op := readWord .rax .rdi 0 3) rfl (by decide) eq3
      rfl rfl rfl (items := [⟨false,addr a.requested,8⟩]) obs0 ?_
    refine prepend ha h3 (h3.memory.symm ▸ bytes) (op := readWord .rcx .rsi 0 3) rfl (by decide) eq6
      rfl rfl rfl (items := [⟨false,addr a.current,8⟩]) obs3 ?_
    refine prepend ha h6 (h6.memory.symm ▸ bytes) (op := i6) rfl (by decide) eq9
      rfl rfl rfl (items := []) rfl ?_
    refine prepend ha h9 (h9.memory.symm ▸ bytes) (op := i9) rfl (by decide) eq11
      rfl rfl rfl (items := []) rfl ?_
    refine prepend ha h11 (h11.memory.symm ▸ bytes) (op := readWord .r8 .rdx 0 3) rfl (by decide) eq14
      rfl rfl rfl (items := [⟨false,addr a.seq,8⟩]) obs11 ?_
    refine prepend ha h14 (h14.memory.symm ▸ bytes) (op := i14) rfl (by decide) eq18
      rfl rfl rfl (items := []) rfl ?_
    refine prepend ha h18 (h18.memory.symm ▸ bytes) (op := i18) rfl (by decide) eq29
      rfl rfl rfl (items := []) rfl ?_
    apply failure ha h29
    rw [mem];exact noWrite path (by decide)
  have path : route m a = .update := by rw [route,ite_eq_right eq,ite_eq_right z]
  rw [path]
  rw [decide_eq_false z,ite_eq_right Bool.false_ne_true] at br18
  let s20 := {s18 with rip := e.base + addr 20}
  have eq20 : s20 = step i18 s18 := br18.symm
  have h20 : At e s20 20 e.cpu.mem := ⟨h18.live,rfl,h18.memory,h18.regs,h18.direction,h18.fp⟩
  have want20 : s20.regs.get .rax = wanted m a := by
    change s14.regs.get .rax = _
    rw [eq14,readStep h11.live];exact want6
  have inc20 : s20.regs.get .r8 = bumped m a := by
    change s14.regs.get .r8 + 1 = _
    rw [v14];rfl
  obtain ⟨s23,eq23⟩ : ∃ t, t = step w0 s20 := ⟨_,rfl⟩
  have ptr20 : s20.regs.get .rsi = addr a.current :=
    (h20.regs _ (by decide) (by decide) (by decide)).trans arg3
  have h23 : At e s23 23 s23.mem := by
    rw [eq23,w0Step h20.live]
    refine ⟨h20.live,?_,rfl,h20.regs,h20.direction,h20.fp⟩
    change s20.rip + addr 3 = _
    rw [h20.pc,BitVec.add_assoc];rfl
  have written23 : s23.mem = s20.mem.writeSize .q (addr a.current) (wanted m a) := by
    rw [eq23,w0Step h20.live,ptr20,want20,← BitVec.ofNat_add];rfl
  have obs20 : accessOf w0 s20 = [⟨true,addr a.current,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,w0,Ea.addr,Ea.offset,ptr20]
  have inc23 : s23.regs.get .r8 = bumped m a := by
    rw [eq23,w0Step h20.live];exact inc20
  have first : ∀ p, ¬Within a.current 8 p → s23.mem.read p = m p := by
    rw [written23,h20.memory,← mem]
    exact writeSize_q_unchanged _ _ _ he.currentFit
  have guard23 : ∀ p, ¬Writable a p → s23.mem.read p = m p :=
    fun p h => first p (fun hp => h (.inl hp))
  obtain ⟨s26,eq26⟩ : ∃ t, t = step w1 s23 := ⟨_,rfl⟩
  have ptr23 : s23.regs.get .rdx = addr a.seq :=
    (h23.regs _ (by decide) (by decide) (by decide)).trans arg11
  have h26 : At e s26 26 s26.mem := by
    rw [eq26,w1Step h23.live]
    refine ⟨h23.live,?_,rfl,h23.regs,h23.direction,h23.fp⟩
    change s23.rip + addr 3 = _
    rw [h23.pc,BitVec.add_assoc];rfl
  have written26 : s26.mem = s23.mem.writeSize .q (addr a.seq) (bumped m a) := by
    rw [eq26,w1Step h23.live,ptr23,inc23,← BitVec.ofNat_add];rfl
  have obs23 : accessOf w1 s23 = [⟨true,addr a.seq,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,w1,Ea.addr,Ea.offset,ptr23]
  refine prepend ha h0 (h0.memory.symm ▸ bytes) (op := readWord .rax .rdi 0 3) rfl (by decide) eq3
    rfl rfl rfl (items := [⟨false,addr a.requested,8⟩]) obs0 ?_
  refine prepend ha h3 (h3.memory.symm ▸ bytes) (op := readWord .rcx .rsi 0 3) rfl (by decide) eq6
    rfl rfl rfl (items := [⟨false,addr a.current,8⟩]) obs3 ?_
  refine prepend ha h6 (h6.memory.symm ▸ bytes) (op := i6) rfl (by decide) eq9
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha h9 (h9.memory.symm ▸ bytes) (op := i9) rfl (by decide) eq11
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha h11 (h11.memory.symm ▸ bytes) (op := readWord .r8 .rdx 0 3) rfl (by decide) eq14
    rfl rfl rfl (items := [⟨false,addr a.seq,8⟩]) obs11 ?_
  refine prepend ha h14 (h14.memory.symm ▸ bytes) (op := i14) rfl (by decide) eq18
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha h18 (h18.memory.symm ▸ bytes) (op := i18) rfl (by decide) eq20
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha h20 (h20.memory.symm ▸ bytes) (op := w0) rfl (by decide) eq23
    rfl rfl rfl (items := [⟨true,addr a.current,8⟩]) obs20 ?_
  refine prepend ha h23 (loaded ha guard23) (op := w1) rfl (by decide) eq26
    rfl rfl rfl (items := [⟨true,addr a.seq,8⟩]) obs23 ?_
  apply success ha h26
  refine changed (m' := s23.mem.read) he path ?_ first ?_ ?_
  · rw [written23];exact ⟨BitVec.isLt _, readLE_write8 _ _ _ he.currentFit⟩
  · rw [written26];exact ⟨BitVec.isLt _, readLE_write8 _ _ _ he.seqFit⟩
  · rw [written26];exact writeSize_q_unchanged _ _ _ he.seqFit

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (path : Path) (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a path)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  cases path <;> simp only [accesses,List.mem_cons,List.not_mem_nil,or_false] at hraw
  · rcases hraw with rfl | rfl | rfl
    · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := false) he.requestFit (by decide) hp)
    · rw [← hwrite];exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.currentFit (by decide) hp))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hstack := codeRetAddr e him j (List.mem_range.mp hj)
      simp [hstack] at outside
  · rcases hraw with rfl | rfl | rfl | rfl
    · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := false) he.requestFit (by decide) hp)
    · rw [← hwrite];exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.currentFit (by decide) hp))
    · rw [← hwrite];exact Or.inr (Or.inr (accessInside (off := 0) (len := 8) (w := false) he.seqFit (by decide) hp))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hstack := codeRetAddr e him j (List.mem_range.mp hj)
      simp [hstack] at outside
  · rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := false) he.requestFit (by decide) hp)
    · rw [← hwrite];exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.currentFit (by decide) hp))
    · rw [← hwrite];exact Or.inr (Or.inr (accessInside (off := 0) (len := 8) (w := false) he.seqFit (by decide) hp))
    · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := true) he.currentFit (by decide) hp)
    · rw [← hwrite];exact Or.inr (accessInside (off := 0) (len := 8) (w := true) he.seqFit (by decide) hp)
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
  obtain ⟨f, hr, hcl, habi, post, hacc, hc, hsp⟩ := execution ha he
  generalize route m a = path at hr hcl hacc hc hsp
  refine ⟨⟨f, project e f (trace e path), ⟨trace e path, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := post.ok
            writes := fun q hq => Or.inl (dataAllowed path ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed path ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => post.frame q hq
            rollback := post.rollback
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by cases path <;> simp [trace,observe])]
                        exact Nat.le_refl _
            steps := by change (trace e path).length ≤ 11;cases path <;> exact Nat.le_of_ble_eq_true rfl }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub pub hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂

  have routeEq := sameRoute he₁ (fun p h => pub p h (fun h => h))
  rw [routeEq] at hacc₁ hc₁ hp₁
  generalize route m₂ a = path at hacc₁ hacc₂ hc₁ hc₂ hp₁ hp₂
  have accessesEq : accesses e₁ a path = accesses e₂ a path := by
    cases path <;> simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩ <;>
    cases path <;> rfl

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeAttnetsSet.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub pub hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  rw [sameRoute he₁ (fun p h => pub p h (fun h => h))]
  cases route m₂ a <;> simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038, 0x30000,0x31000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.requested)).set .rsi (addr args.current)).set .rdx (addr args.seq)).set .rsp 0x10008 }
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
      · change ¬(Within 0x20038 8 p ∨ Within 0x30000 8 p ∨ Within 0x31000 8 p); unfold Within; omega
      · change ¬(Within 0x30000 8 p ∨ Within 0x31000 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p ∨ Within 0x31000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_attnets_set
