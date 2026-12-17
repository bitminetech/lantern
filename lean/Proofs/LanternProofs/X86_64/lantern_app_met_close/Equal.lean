import LanternReference.AppMetClose
import LanternModels.X86_64.lantern_app_met_closeImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_app_met_close

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetClose Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 7

abbrev imageBytes := lantern_app_met_close.bytes0
private abbrev bodyLen := 32

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def sizeWord : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.imm 24),7⟩
private def tagWord : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 8}) (.imm 5),8⟩
private def callWord : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 16}) (.reg .rax),4⟩
private def modeWord : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.imm 3),7⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,readWord .rax .rdi 0 3,[0x48,0x8b,0x07]),
   (3,sizeWord,[0x48,0xc7,0x02,24,0,0,0]),
   (10,tagWord,[0x48,0xc7,0x42,8,5,0,0,0]),
   (18,callWord,[0x48,0x89,0x42,16]),
   (22,modeWord,[0x48,0xc7,0x06,3,0,0,0]),
   (29,zeroStatus,[0x31,0xc0]),
   (31,returnInstr,[0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r11 → t.regs.get g = s.regs.get g)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .r11 := by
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



private theorem sizeWordStep {s : Cpu} (h : s.ms = none) :
    step sizeWord s = (s.writeMem .q (s.regs.get .rdx + addr 0) (addr 24)).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,sizeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl



private theorem tagWordStep {s : Cpu} (h : s.ms = none) :
    step tagWord s = (s.writeMem .q (s.regs.get .rdx + addr 8) (addr 5)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,tagWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl



private theorem modeWordStep {s : Cpu} (h : s.ms = none) :
    step modeWord s = (s.writeMem .q (s.regs.get .rsi + addr 0) (addr 3)).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,modeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl



private theorem callWordStep {s : Cpu} (h : s.ms = none) :
    step callWord s = (s.writeMem .q (s.regs.get .rdx + addr 16)
      (s.regs.get .rax)).setRip (s.rip + addr 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,callWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

variable {e : Env} {m : Memory} {a : Args}
private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.view,8⟩,⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,⟨true,addr a.mode,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])


  have mode : e.cpu.regs.get .rsi = addr a.mode := ha.2.argValues 1 (by simp [argsList])
  have output : e.cpu.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have read0 : s0.regs.get .rdi + addr 0 = addr a.view := by
    rw [h0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s1,eq1⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have h1 : At e s1 3 e.cpu.mem := by
    rw [eq1,readStep h0.live]
    refine h0.same (len := 3) h0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim
  have v1 : s1.regs.get .rax = addr (u64At m a.view) := by
    rw [eq1,readStep h0.live,Cpu.setRip_regs,setReg_q_same,read0]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.viewFit

  have c1 : Filled m a 0 s1.mem.read := by
    rw [h1.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  obtain ⟨s2,eq2⟩ : ∃ t, t = step sizeWord s1 := ⟨_,rfl⟩
  have write1 : s1.regs.get .rdx + addr 0 = addr (cell a 0) := by
    rw [h1.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add] <;> rfl
  have h2 : At e s2 10 s2.mem := by
    rw [eq2,sizeWordStep h1.live]
    refine ⟨h1.live,?_,rfl,h1.regs,h1.direction,h1.fp⟩
    change s1.rip + addr 7 = _
    rw [h1.pc,BitVec.add_assoc];rfl
  have c2 : Filled m a 1 s2.mem.read := by
    rw [eq2,sizeWordStep h1.live]
    change Filled _ _ _ (s1.mem.writeSize .q _ _).read
    rw [write1]
    have hf := he.wordFit (by decide : 0 < 4)
    exact c1.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s1.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s1.mem _ _ hf)
  have v2 : s2.regs.get .rax = addr (u64At m a.view) := by rw [eq2,sizeWordStep h1.live];exact v1
  obtain ⟨s3,eq3⟩ : ∃ t, t = step tagWord s2 := ⟨_,rfl⟩
  have write2 : s2.regs.get .rdx + addr 8 = addr (cell a 1) := by
    rw [h2.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add] <;> rfl
  have h3 : At e s3 18 s3.mem := by
    rw [eq3,tagWordStep h2.live]
    refine ⟨h2.live,?_,rfl,h2.regs,h2.direction,h2.fp⟩
    change s2.rip + addr 8 = _
    rw [h2.pc,BitVec.add_assoc];rfl
  have c3 : Filled m a 2 s3.mem.read := by
    rw [eq3,tagWordStep h2.live]
    change Filled _ _ _ (s2.mem.writeSize .q _ _).read
    rw [write2]
    have hf := he.wordFit (by decide : 1 < 4)
    exact c2.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s2.mem _ (addr (value m a 1)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 1))⟩
      (writeSize_q_unchanged s2.mem _ _ hf)
  have v3 : s3.regs.get .rax = addr (u64At m a.view) := by rw [eq3,tagWordStep h2.live];exact v2
  obtain ⟨s4,eq4⟩ : ∃ t, t = step callWord s3 := ⟨_,rfl⟩
  have write3 : s3.regs.get .rdx + addr 16 = addr (cell a 2) := by
    rw [h3.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add] <;> rfl
  have h4 : At e s4 22 s4.mem := by
    rw [eq4,callWordStep h3.live]
    refine ⟨h3.live,?_,rfl,h3.regs,h3.direction,h3.fp⟩
    change s3.rip + addr 4 = _
    rw [h3.pc,BitVec.add_assoc];rfl
  have c4 : Filled m a 3 s4.mem.read := by
    rw [eq4,callWordStep h3.live]
    change Filled _ _ _ (s3.mem.writeSize .q _ _).read
    rw [write3,v3]
    have hf := he.wordFit (by decide : 2 < 4)
    exact c3.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s3.mem _ (addr (value m a 2)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 2))⟩
      (writeSize_q_unchanged s3.mem _ _ hf)
  obtain ⟨s5,eq5⟩ : ∃ t, t = step modeWord s4 := ⟨_,rfl⟩
  have write4 : s4.regs.get .rsi + addr 0 = addr (cell a 3) := by
    rw [h4.regs _ (by decide) (by decide) (by decide),mode,← BitVec.ofNat_add] <;> rfl
  have h5 : At e s5 29 s5.mem := by
    rw [eq5,modeWordStep h4.live]
    refine ⟨h4.live,?_,rfl,h4.regs,h4.direction,h4.fp⟩
    change s4.rip + addr 7 = _
    rw [h4.pc,BitVec.add_assoc];rfl
  have c5 : Filled m a 4 s5.mem.read := by
    rw [eq5,modeWordStep h4.live]
    change Filled _ _ _ (s4.mem.writeSize .q _ _).read
    rw [write4]
    have hf := he.wordFit (by decide : 3 < 4)
    exact c4.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s4.mem _ (addr (value m a 3)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 3))⟩
      (writeSize_q_unchanged s4.mem _ _ hf)
  refine prepend ha h0 bytes (op := readWord .rax .rdi 0 3) rfl (by decide) eq1 rfl rfl rfl
    (items := [⟨false,addr a.view,8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> simpa using read0
  refine prepend ha h1 (loaded ha c1.frame) (op := sizeWord) rfl (by decide) eq2 rfl rfl rfl
    (items := [⟨true,addr (cell a 0),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,sizeWord,Ea.addr,Ea.offset]
    <;> simpa using write1
  refine prepend ha h2 (loaded ha c2.frame) (op := tagWord) rfl (by decide) eq3 rfl rfl rfl
    (items := [⟨true,addr (cell a 1),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,tagWord,Ea.addr,Ea.offset]
    <;> simpa using write2
  refine prepend ha h3 (loaded ha c3.frame) (op := callWord) rfl (by decide) eq4 rfl rfl rfl
    (items := [⟨true,addr (cell a 2),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,callWord,Ea.addr,Ea.offset]
    <;> simpa using write3
  refine prepend ha h4 (loaded ha c4.frame) (op := modeWord) rfl (by decide) eq5 rfl rfl rfl
    (items := [⟨true,addr (cell a 3),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,modeWord,Ea.addr,Ea.offset]
    <;> simpa using write4
  obtain ⟨s6,eq6⟩ : ∃ b, b = step zeroStatus s5 := ⟨_,rfl⟩
  obtain ⟨h6,v6⟩ := zeroed h5 eq6
  exact prepend ha h5 (loaded ha c5.frame) (op := zeroStatus) rfl (by decide) eq6
    rfl rfl rfl (items := []) rfl (done ha 31 rfl (by decide) s6 h6 0 v6 ⟨c5.finish he,c5.frame⟩)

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
  · rw [← hwrite];exact accessInside (off := 0) (len := 8) (w := false) he.viewFit (by decide) hp

  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 8) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact Or.inl (accessInside (off := 16) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 0) (len := 8) (w := true) he.modeFit (by decide) hp)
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
            steps := Nat.le_refl 7 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.AppMetClose.ControlTrace (machine) controlExecution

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
  let args : Args := ⟨0x20038, 0x20040, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.view)).set .rsi (addr args.mode)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
      · change ¬Within 0x20038 8 p; unfold Within; omega
      · change ¬(Within 0x30000 24 p ∨ Within 0x20040 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 24 p ∨ Within 0x20040 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_app_met_close
