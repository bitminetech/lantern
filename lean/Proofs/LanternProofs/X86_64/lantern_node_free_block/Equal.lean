import LanternReference.NodeFreeBlock
import LanternModels.X86_64.lantern_node_free_blockImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_free_block

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeFreeBlock Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 16

abbrev imageBytes := lantern_node_free_block.bytes0
private abbrev bodyLen := 105

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def w0 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax),3⟩

private def w1 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 0}) (.imm 18446744073709551615),7⟩
private def w2 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 8}) (.imm 18446744073709551615),8⟩
private def w3 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 16}) (.imm 18446744073709551615),8⟩
private def w4 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 24}) (.imm 18446744073709551615),8⟩
private def w5 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 32}) (.imm 18446744073709551615),8⟩
private def w6 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 40}) (.imm 18446744073709551615),8⟩
private def w7 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 48}) (.imm 18446744073709551615),8⟩
private def w8 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 56}) (.imm 18446744073709551615),8⟩
private def w9 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 64}) (.imm 18446744073709551615),8⟩
private def w10 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 72}) (.imm 0),8⟩
private def w11 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 80}) (.imm 0),8⟩
private def w12 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 88}) (.imm 9),8⟩
def program : List (Nat × Instr × List UInt8) :=
  [(0,readWord .rax .rdi 72 4,[0x48,0x8b,0x47,72]),
   (4,w0,[0x48,0x89,6]),
   (7,w1,[72, 199, 7, 255, 255, 255, 255]),
   (14,w2,[72, 199, 71, 8, 255, 255, 255, 255]),
   (22,w3,[72, 199, 71, 16, 255, 255, 255, 255]),
   (30,w4,[72, 199, 71, 24, 255, 255, 255, 255]),
   (38,w5,[72, 199, 71, 32, 255, 255, 255, 255]),
   (46,w6,[72, 199, 71, 40, 255, 255, 255, 255]),
   (54,w7,[72, 199, 71, 48, 255, 255, 255, 255]),
   (62,w8,[72, 199, 71, 56, 255, 255, 255, 255]),
   (70,w9,[72, 199, 71, 64, 255, 255, 255, 255]),
   (78,w10,[72, 199, 71, 72, 0, 0, 0, 0]),
   (86,w11,[72, 199, 71, 80, 0, 0, 0, 0]),
   (94,w12,[72, 199, 71, 88, 9, 0, 0, 0]),
   (102,zeroStatus,[0x31,0xc0]),
   (104,returnInstr,[0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r10 ∧ g ≠ .r11 := by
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


private theorem w0Step {s : Cpu} (h : s.ms = none) :
    step w0 s = (s.writeMem .q (s.regs.get .rsi + addr 0) (s.regs.get .rax)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w1Step {s : Cpu} (h : s.ms = none) :
    step w1 s = (s.writeMem .q (s.regs.get .rdi + addr 0) (addr 18446744073709551615)).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w2Step {s : Cpu} (h : s.ms = none) :
    step w2 s = (s.writeMem .q (s.regs.get .rdi + addr 8) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w3Step {s : Cpu} (h : s.ms = none) :
    step w3 s = (s.writeMem .q (s.regs.get .rdi + addr 16) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w4Step {s : Cpu} (h : s.ms = none) :
    step w4 s = (s.writeMem .q (s.regs.get .rdi + addr 24) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w5Step {s : Cpu} (h : s.ms = none) :
    step w5 s = (s.writeMem .q (s.regs.get .rdi + addr 32) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w6Step {s : Cpu} (h : s.ms = none) :
    step w6 s = (s.writeMem .q (s.regs.get .rdi + addr 40) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w7Step {s : Cpu} (h : s.ms = none) :
    step w7 s = (s.writeMem .q (s.regs.get .rdi + addr 48) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w8Step {s : Cpu} (h : s.ms = none) :
    step w8 s = (s.writeMem .q (s.regs.get .rdi + addr 56) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w9Step {s : Cpu} (h : s.ms = none) :
    step w9 s = (s.writeMem .q (s.regs.get .rdi + addr 64) (addr 18446744073709551615)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w10Step {s : Cpu} (h : s.ms = none) :
    step w10 s = (s.writeMem .q (s.regs.get .rdi + addr 72) (addr 0)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w11Step {s : Cpu} (h : s.ms = none) :
    step w11 s = (s.writeMem .q (s.regs.get .rdi + addr 80) (addr 0)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


private theorem w12Step {s : Cpu} (h : s.ms = none) :
    step w12 s = (s.writeMem .q (s.regs.get .rdi + addr 88) (addr 9)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,w12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl


variable {e : Env} {m : Memory} {a : Args}
private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)
private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+72),8⟩,⟨true,addr a.out,8⟩,⟨true,addr a.view,8⟩,
   ⟨true,addr (a.view+8),8⟩,⟨true,addr (a.view+16),8⟩,
   ⟨true,addr (a.view+24),8⟩,
   ⟨true,addr (a.view+32),8⟩,
   ⟨true,addr (a.view+40),8⟩,
   ⟨true,addr (a.view+48),8⟩,
   ⟨true,addr (a.view+56),8⟩,
   ⟨true,addr (a.view+64),8⟩,
   ⟨true,addr (a.view+72),8⟩,
   ⟨true,addr (a.view+80),8⟩,
   ⟨true,addr (a.view+88),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])

  have output : e.cpu.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  have read0 : s0.regs.get .rdi + addr 72 = addr (a.view+72) := by
    rw [h0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  obtain ⟨s1,eq1⟩ : ∃ b, b = step (readWord .rax .rdi 72 4) s0 := ⟨_,rfl⟩
  have h1 : At e s1 4 e.cpu.mem := by
    rw [eq1,readStep h0.live]
    refine h0.same (len := 4) h0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim
  have v1 : s1.regs.get .rax = addr (u64At m (a.view+72)) := by
    rw [eq1,readStep h0.live,Cpu.setRip_regs,setReg_q_same,read0]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.input
  have c1 : Filled m a 0 s1.mem.read := by
    rw [h1.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  obtain ⟨s2,eq2⟩ : ∃ t, t = step w0 s1 := ⟨_,rfl⟩
  have write1 : s1.regs.get .rsi + addr 0 = addr (cell a 0) := by
    rw [h1.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  have h2 : At e s2 7 s2.mem := by
    rw [eq2,w0Step h1.live]
    refine ⟨h1.live,?_,rfl,h1.regs,h1.direction,h1.fp⟩
    change s1.rip + addr 3 = _
    rw [h1.pc,BitVec.add_assoc];rfl
  have c2 : Filled m a 1 s2.mem.read := by
    rw [eq2,w0Step h1.live]
    change Filled _ _ _ (s1.mem.writeSize .q _ _).read
    rw [write1,v1]
    have hf := he.wordFit (by decide : 0 < 13)
    exact c1.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s1.mem _ (addr (u64At m (a.view+72))) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s1.mem _ _ hf)
  obtain ⟨s3,eq3⟩ : ∃ t, t = step w1 s2 := ⟨_,rfl⟩
  have write2 : s2.regs.get .rdi + addr 0 = addr (cell a 1) := by
    rw [h2.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h3 : At e s3 14 s3.mem := by
    rw [eq3,w1Step h2.live]
    refine ⟨h2.live,?_,rfl,h2.regs,h2.direction,h2.fp⟩
    change s2.rip + addr 7 = _
    rw [h2.pc,BitVec.add_assoc];rfl
  have c3 : Filled m a 2 s3.mem.read := by
    rw [eq3,w1Step h2.live]
    change Filled _ _ _ (s2.mem.writeSize .q _ _).read
    rw [write2]
    have hf := he.wordFit (by decide : 1 < 13)
    exact c2.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s2.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 1))⟩
      (writeSize_q_unchanged s2.mem _ _ hf)
  obtain ⟨s4,eq4⟩ : ∃ t, t = step w2 s3 := ⟨_,rfl⟩
  have write3 : s3.regs.get .rdi + addr 8 = addr (cell a 2) := by
    rw [h3.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h4 : At e s4 22 s4.mem := by
    rw [eq4,w2Step h3.live]
    refine ⟨h3.live,?_,rfl,h3.regs,h3.direction,h3.fp⟩
    change s3.rip + addr 8 = _
    rw [h3.pc,BitVec.add_assoc];rfl
  have c4 : Filled m a 3 s4.mem.read := by
    rw [eq4,w2Step h3.live]
    change Filled _ _ _ (s3.mem.writeSize .q _ _).read
    rw [write3]
    have hf := he.wordFit (by decide : 2 < 13)
    exact c3.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s3.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 2))⟩
      (writeSize_q_unchanged s3.mem _ _ hf)
  obtain ⟨s5,eq5⟩ : ∃ t, t = step w3 s4 := ⟨_,rfl⟩
  have write4 : s4.regs.get .rdi + addr 16 = addr (cell a 3) := by
    rw [h4.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h5 : At e s5 30 s5.mem := by
    rw [eq5,w3Step h4.live]
    refine ⟨h4.live,?_,rfl,h4.regs,h4.direction,h4.fp⟩
    change s4.rip + addr 8 = _
    rw [h4.pc,BitVec.add_assoc];rfl
  have c5 : Filled m a 4 s5.mem.read := by
    rw [eq5,w3Step h4.live]
    change Filled _ _ _ (s4.mem.writeSize .q _ _).read
    rw [write4]
    have hf := he.wordFit (by decide : 3 < 13)
    exact c4.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s4.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 3))⟩
      (writeSize_q_unchanged s4.mem _ _ hf)
  obtain ⟨s6,eq6⟩ : ∃ t, t = step w4 s5 := ⟨_,rfl⟩
  have write5 : s5.regs.get .rdi + addr 24 = addr (cell a 4) := by
    rw [h5.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h6 : At e s6 38 s6.mem := by
    rw [eq6,w4Step h5.live]
    refine ⟨h5.live,?_,rfl,h5.regs,h5.direction,h5.fp⟩
    change s5.rip + addr 8 = _
    rw [h5.pc,BitVec.add_assoc];rfl
  have c6 : Filled m a 5 s6.mem.read := by
    rw [eq6,w4Step h5.live]
    change Filled _ _ _ (s5.mem.writeSize .q _ _).read
    rw [write5]
    have hf := he.wordFit (by decide : 4 < 13)
    exact c5.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s5.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 4))⟩
      (writeSize_q_unchanged s5.mem _ _ hf)
  obtain ⟨s7,eq7⟩ : ∃ t, t = step w5 s6 := ⟨_,rfl⟩
  have write6 : s6.regs.get .rdi + addr 32 = addr (cell a 5) := by
    rw [h6.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h7 : At e s7 46 s7.mem := by
    rw [eq7,w5Step h6.live]
    refine ⟨h6.live,?_,rfl,h6.regs,h6.direction,h6.fp⟩
    change s6.rip + addr 8 = _
    rw [h6.pc,BitVec.add_assoc];rfl
  have c7 : Filled m a 6 s7.mem.read := by
    rw [eq7,w5Step h6.live]
    change Filled _ _ _ (s6.mem.writeSize .q _ _).read
    rw [write6]
    have hf := he.wordFit (by decide : 5 < 13)
    exact c6.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s6.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 5))⟩
      (writeSize_q_unchanged s6.mem _ _ hf)
  obtain ⟨s8,eq8⟩ : ∃ t, t = step w6 s7 := ⟨_,rfl⟩
  have write7 : s7.regs.get .rdi + addr 40 = addr (cell a 6) := by
    rw [h7.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h8 : At e s8 54 s8.mem := by
    rw [eq8,w6Step h7.live]
    refine ⟨h7.live,?_,rfl,h7.regs,h7.direction,h7.fp⟩
    change s7.rip + addr 8 = _
    rw [h7.pc,BitVec.add_assoc];rfl
  have c8 : Filled m a 7 s8.mem.read := by
    rw [eq8,w6Step h7.live]
    change Filled _ _ _ (s7.mem.writeSize .q _ _).read
    rw [write7]
    have hf := he.wordFit (by decide : 6 < 13)
    exact c7.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s7.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 6))⟩
      (writeSize_q_unchanged s7.mem _ _ hf)
  obtain ⟨s9,eq9⟩ : ∃ t, t = step w7 s8 := ⟨_,rfl⟩
  have write8 : s8.regs.get .rdi + addr 48 = addr (cell a 7) := by
    rw [h8.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h9 : At e s9 62 s9.mem := by
    rw [eq9,w7Step h8.live]
    refine ⟨h8.live,?_,rfl,h8.regs,h8.direction,h8.fp⟩
    change s8.rip + addr 8 = _
    rw [h8.pc,BitVec.add_assoc];rfl
  have c9 : Filled m a 8 s9.mem.read := by
    rw [eq9,w7Step h8.live]
    change Filled _ _ _ (s8.mem.writeSize .q _ _).read
    rw [write8]
    have hf := he.wordFit (by decide : 7 < 13)
    exact c8.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s8.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 7))⟩
      (writeSize_q_unchanged s8.mem _ _ hf)
  obtain ⟨s10,eq10⟩ : ∃ t, t = step w8 s9 := ⟨_,rfl⟩
  have write9 : s9.regs.get .rdi + addr 56 = addr (cell a 8) := by
    rw [h9.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h10 : At e s10 70 s10.mem := by
    rw [eq10,w8Step h9.live]
    refine ⟨h9.live,?_,rfl,h9.regs,h9.direction,h9.fp⟩
    change s9.rip + addr 8 = _
    rw [h9.pc,BitVec.add_assoc];rfl
  have c10 : Filled m a 9 s10.mem.read := by
    rw [eq10,w8Step h9.live]
    change Filled _ _ _ (s9.mem.writeSize .q _ _).read
    rw [write9]
    have hf := he.wordFit (by decide : 8 < 13)
    exact c9.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s9.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 8))⟩
      (writeSize_q_unchanged s9.mem _ _ hf)
  obtain ⟨s11,eq11⟩ : ∃ t, t = step w9 s10 := ⟨_,rfl⟩
  have write10 : s10.regs.get .rdi + addr 64 = addr (cell a 9) := by
    rw [h10.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h11 : At e s11 78 s11.mem := by
    rw [eq11,w9Step h10.live]
    refine ⟨h10.live,?_,rfl,h10.regs,h10.direction,h10.fp⟩
    change s10.rip + addr 8 = _
    rw [h10.pc,BitVec.add_assoc];rfl
  have c11 : Filled m a 10 s11.mem.read := by
    rw [eq11,w9Step h10.live]
    change Filled _ _ _ (s10.mem.writeSize .q _ _).read
    rw [write10]
    have hf := he.wordFit (by decide : 9 < 13)
    exact c10.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s10.mem _ (addr 18446744073709551615) hf).trans (Nat.mod_eq_of_lt (valueLt m a 9))⟩
      (writeSize_q_unchanged s10.mem _ _ hf)
  obtain ⟨s12,eq12⟩ : ∃ t, t = step w10 s11 := ⟨_,rfl⟩
  have write11 : s11.regs.get .rdi + addr 72 = addr (cell a 10) := by
    rw [h11.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h12 : At e s12 86 s12.mem := by
    rw [eq12,w10Step h11.live]
    refine ⟨h11.live,?_,rfl,h11.regs,h11.direction,h11.fp⟩
    change s11.rip + addr 8 = _
    rw [h11.pc,BitVec.add_assoc];rfl
  have c12 : Filled m a 11 s12.mem.read := by
    rw [eq12,w10Step h11.live]
    change Filled _ _ _ (s11.mem.writeSize .q _ _).read
    rw [write11]
    have hf := he.wordFit (by decide : 10 < 13)
    exact c11.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s11.mem _ (addr 0) hf).trans (Nat.mod_eq_of_lt (valueLt m a 10))⟩
      (writeSize_q_unchanged s11.mem _ _ hf)
  obtain ⟨s13,eq13⟩ : ∃ t, t = step w11 s12 := ⟨_,rfl⟩
  have write12 : s12.regs.get .rdi + addr 80 = addr (cell a 11) := by
    rw [h12.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h13 : At e s13 94 s13.mem := by
    rw [eq13,w11Step h12.live]
    refine ⟨h12.live,?_,rfl,h12.regs,h12.direction,h12.fp⟩
    change s12.rip + addr 8 = _
    rw [h12.pc,BitVec.add_assoc];rfl
  have c13 : Filled m a 12 s13.mem.read := by
    rw [eq13,w11Step h12.live]
    change Filled _ _ _ (s12.mem.writeSize .q _ _).read
    rw [write12]
    have hf := he.wordFit (by decide : 11 < 13)
    exact c12.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s12.mem _ (addr 0) hf).trans (Nat.mod_eq_of_lt (valueLt m a 11))⟩
      (writeSize_q_unchanged s12.mem _ _ hf)
  obtain ⟨s14,eq14⟩ : ∃ t, t = step w12 s13 := ⟨_,rfl⟩
  have write13 : s13.regs.get .rdi + addr 88 = addr (cell a 12) := by
    rw [h13.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add];rfl
  have h14 : At e s14 102 s14.mem := by
    rw [eq14,w12Step h13.live]
    refine ⟨h13.live,?_,rfl,h13.regs,h13.direction,h13.fp⟩
    change s13.rip + addr 8 = _
    rw [h13.pc,BitVec.add_assoc];rfl
  have c14 : Filled m a 13 s14.mem.read := by
    rw [eq14,w12Step h13.live]
    change Filled _ _ _ (s13.mem.writeSize .q _ _).read
    rw [write13]
    have hf := he.wordFit (by decide : 12 < 13)
    exact c13.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s13.mem _ (addr 9) hf).trans (Nat.mod_eq_of_lt (valueLt m a 12))⟩
      (writeSize_q_unchanged s13.mem _ _ hf)
  refine prepend ha h0 (h0.memory.symm ▸ bytes) (op := readWord .rax .rdi 72 4) rfl (by decide) eq1 rfl rfl rfl
    (items := [⟨false,addr (a.view+72),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact read0
  refine prepend ha h1 (loaded ha c1.frame) (op := w0) rfl (by decide) eq2 rfl rfl rfl
    (items := [⟨true,addr (cell a 0),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w0,Ea.addr,Ea.offset]
    <;> exact (h1.regs _ (by decide) (by decide) (by decide)).trans output
  refine prepend ha h2 (loaded ha c2.frame) (op := w1) rfl (by decide) eq3 rfl rfl rfl
    (items := [⟨true,addr (cell a 1),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w1,Ea.addr,Ea.offset]
    <;> exact (h2.regs _ (by decide) (by decide) (by decide)).trans input
  refine prepend ha h3 (loaded ha c3.frame) (op := w2) rfl (by decide) eq4 rfl rfl rfl
    (items := [⟨true,addr (cell a 2),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w2,Ea.addr,Ea.offset]
    <;> exact write3
  refine prepend ha h4 (loaded ha c4.frame) (op := w3) rfl (by decide) eq5 rfl rfl rfl
    (items := [⟨true,addr (cell a 3),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w3,Ea.addr,Ea.offset]
    <;> exact write4
  refine prepend ha h5 (loaded ha c5.frame) (op := w4) rfl (by decide) eq6 rfl rfl rfl
    (items := [⟨true,addr (cell a 4),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w4,Ea.addr,Ea.offset]
    <;> exact write5
  refine prepend ha h6 (loaded ha c6.frame) (op := w5) rfl (by decide) eq7 rfl rfl rfl
    (items := [⟨true,addr (cell a 5),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w5,Ea.addr,Ea.offset]
    <;> exact write6
  refine prepend ha h7 (loaded ha c7.frame) (op := w6) rfl (by decide) eq8 rfl rfl rfl
    (items := [⟨true,addr (cell a 6),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w6,Ea.addr,Ea.offset]
    <;> exact write7
  refine prepend ha h8 (loaded ha c8.frame) (op := w7) rfl (by decide) eq9 rfl rfl rfl
    (items := [⟨true,addr (cell a 7),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w7,Ea.addr,Ea.offset]
    <;> exact write8
  refine prepend ha h9 (loaded ha c9.frame) (op := w8) rfl (by decide) eq10 rfl rfl rfl
    (items := [⟨true,addr (cell a 8),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w8,Ea.addr,Ea.offset]
    <;> exact write9
  refine prepend ha h10 (loaded ha c10.frame) (op := w9) rfl (by decide) eq11 rfl rfl rfl
    (items := [⟨true,addr (cell a 9),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w9,Ea.addr,Ea.offset]
    <;> exact write10
  refine prepend ha h11 (loaded ha c11.frame) (op := w10) rfl (by decide) eq12 rfl rfl rfl
    (items := [⟨true,addr (cell a 10),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w10,Ea.addr,Ea.offset]
    <;> exact write11
  refine prepend ha h12 (loaded ha c12.frame) (op := w11) rfl (by decide) eq13 rfl rfl rfl
    (items := [⟨true,addr (cell a 11),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w11,Ea.addr,Ea.offset]
    <;> exact write12
  refine prepend ha h13 (loaded ha c13.frame) (op := w12) rfl (by decide) eq14 rfl rfl rfl
    (items := [⟨true,addr (cell a 12),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,w12,Ea.addr,Ea.offset]
    <;> exact write13
  obtain ⟨s15,eq15⟩ : ∃ b, b = step zeroStatus s14 := ⟨_,rfl⟩
  obtain ⟨h15,v15⟩ := zeroed h14 eq15
  exact prepend ha h14 (loaded ha c14.frame) (op := zeroStatus) rfl (by decide) eq15
    rfl rfl rfl (items := []) rfl (done ha 104 rfl (by decide) s15 h15 0 v15 ⟨c14.finish he,c14.frame⟩)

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

  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact accessInside (off := 0) (len := 8) (w := false) he.input (by decide) hp
  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 0) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 8) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 16) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 24) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 32) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 40) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 48) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 56) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 64) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 72) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 80) (len := 8) (w := true) he.viewFit (by decide) hp)
  · rw [← hwrite];exact Or.inr (accessInside (off := 88) (len := 8) (w := true) he.viewFit (by decide) hp)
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
            steps := Nat.le_refl 16 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeFreeBlock.ControlTrace (machine) controlExecution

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
      · change ¬Within (0x20038+72) 8 p; unfold Within; omega
      · change ¬(Within 0x30000 8 p ∨ Within 0x20038 96 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p ∨ Within 0x20038 96 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_free_block
