import LanternReference.ProduceRoom
import LanternModels.X86_64.lantern_produce_roomImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProduceRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000


abbrev imageBytes := lantern_produce_room.bytes0


abbrev stepBound (_ : Memory) (_ : Args) : Nat := 10

private def getOffset : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def getLength : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def getCap : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rdi }), 3⟩
private abbrev rejectCode : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private abbrev sumOp : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rsi), 3⟩
private abbrev cmpOp : Instr := ⟨.bin .cmp .q (.reg .rdi) (.reg .rcx), 3⟩
private abbrev below (delta : Val) : Instr := ⟨.jcc .b delta, 2⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, getOffset, [0x48,0x8b,0x0e]),
   (3, getLength, [0x48,0x8b,0x76,8]),
   (7, getCap, [0x48,0x8b,0x3f]),
   (10, rejectCode, [0xb8,1,0,0,0]),
   (15, sumOp, [0x48,1,0xf1]),
   (18, below 7, [0x72,7]),
   (20, cmpOp, [0x48,0x39,0xcf]),
   (23, below 2, [0x72,2]),
   (25, zeroStatus, [0x31,0xc0]),
   (27, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 28 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .rsi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .rsi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem getOffsetStep {s : Cpu} (h : s.ms = none) :
    X86.step getOffset s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getOffset, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getLengthStep {s : Cpu} (h : s.ms = none) :
    X86.step getLength s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getLength, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getCapStep {s : Cpu} (h : s.ms = none) :
    X86.step getCap s =
      (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .rdi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getCap, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]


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
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

private theorem doReject (s : Cpu) (live : Live s) :
    step rejectCode s = (s.setReg .q .rax 1).setRip (s.rip + 5) := by
  unfold rejectCode; rw [step_mov_reg_imm .d .rax _ live]; rfl

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]


private theorem ccCarry (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q a b f) = decide (a+b < b) := by
  simp only [Cc.eval,Flags.add,Flags.addCF,uval_q,BitVec.lt_def,BitVec.toNat_add]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (2^64 ≤ a.toNat + b.toNat) ↔ ((a.toNat+b.toNat) % 2^64 < b.toNat)
  omega

private abbrev Log := List (Val × Instr)

private def Runs (e : Env) (s : Cpu) (status : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = status ∧
    machine.returned e f ∧ f.mem = e.cpu.mem ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} (h : At e s i e.cpu.mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)

private theorem finish {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {u : Cpu} (p : At e u 27 e.cpu.mem) {status : Nat} (v : (u.regs.get .rax).toNat = status) :
    Runs e u status [(e.base+addr 27,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : u.mem.readSize .q (u.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
  have can : canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr u
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 u p.live can
  have statusEq : (f.regs.get .rax).toNat = status := by
    exact (congrArg BitVec.toNat (gf .rax (by decide))).trans v
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem, ?_, ?_, dff.trans p.direction⟩
    · exact spf.trans (congrArg (· + 8) p.sp)
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdi ∧ g ≠ .rsi := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  refine ⟨f,?_,rfl,statusEq,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (loaded ha p) p.pc rfl (by rw [bodySize]; decide)) (.nil _)
  · rw [← p.sp]; rfl
  · intro z hz
    simp only [observe,List.map_cons,List.map_nil,List.mem_singleton] at hz
    rw [hz]; exact p.sp

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (h : At e s i e.cpu.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 28) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e t n rest remaining) :
    Runs e s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (loaded ha h) h.pc found (by rw [bodySize]; exact fits)) ?_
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

private theorem branch {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (h : At e s i e.cpu.mem) (delta : Val)
    (ht : t = step (below delta) s)
    (offset : addr (i+2) + delta = addr 27) (P : Prop) [Decidable P]
    (flag : Cc.b.eval s.flags = decide P) :
    At e t (if P then 27 else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have jump : s.rip + addr 2 + delta = e.base + addr 27 := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [jump]; exact ((loaded ha h).2 ⟨27,by rw [bodySize];decide⟩).1
  rw [ht,below,step_jcc .b delta h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,jump,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  split <;> rfl

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,getOffset)::(e.base+addr 3,getLength)::(e.base+addr 7,getCap)::
  (e.base+addr 10,rejectCode)::(e.base+addr 15,sumOp)::(e.base+addr 18,below 7)::
  match path m a with
  | .wrap => [(e.base+addr 27,returnInstr)]
  | .short => [(e.base+addr 20,cmpOp),(e.base+addr 23,below 2),(e.base+addr 27,returnInstr)]
  | .fits => [(e.base+addr 20,cmpOp),(e.base+addr 23,below 2),(e.base+addr 25,zeroStatus),(e.base+addr 27,returnInstr)]

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.span,8⟩,⟨false,addr (a.span+8),8⟩,⟨false,addr a.cap,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e e.cpu (ref m a) (trace e m a) (accesses e a) := by
  have h := ha.2
  let s0 := e.cpu
  have p0 : At e s0 0 e.cpu.mem :=
    ⟨h.live, by rw [← ha.1.offset]; exact h.pc, rfl, fun _ _ _ _ _ => rfl,h.direction,rfl⟩
  have cap0 : s0.regs.get .rdi = addr a.cap := h.argValues 0 (by simp [argsList])
  have span0 : s0.regs.get .rsi = addr a.span := h.argValues 1 (by simp [argsList])
  obtain ⟨s1,h1⟩ : ∃ s, s = step getOffset s0 := ⟨_,rfl⟩
  have p1 : At e s1 3 e.cpu.mem := by
    rw [h1,getOffsetStep p0.live]
    refine p0.same (len := 3) p0.live rfl rfl ?_ rfl rfl
    intro j a b c d
    cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim | exact (c rfl).elim | exact (d rfl).elim
  obtain ⟨s2,h2⟩ : ∃ s, s = step getLength s1 := ⟨_,rfl⟩
  have p2 : At e s2 7 e.cpu.mem := by
    rw [h2,getLengthStep p1.live]
    refine p1.same (len := 4) p1.live rfl rfl ?_ rfl rfl
    intro j a b c d
    cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim | exact (c rfl).elim | exact (d rfl).elim
  obtain ⟨s3,h3⟩ : ∃ s, s = step getCap s2 := ⟨_,rfl⟩
  have p3 : At e s3 10 e.cpu.mem := by
    rw [h3,getCapStep p2.live]
    refine p2.same (len := 3) p2.live rfl rfl ?_ rfl rfl
    intro j a b c d
    cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim | exact (c rfl).elim | exact (d rfl).elim
  obtain ⟨s4,h4⟩ : ∃ s, s = step rejectCode s3 := ⟨_,rfl⟩
  have p4 : At e s4 15 e.cpu.mem := by
    rw [h4,doReject _ p3.live]
    refine p3.same (len := 5) p3.live rfl rfl ?_ rfl rfl
    intro j a b c d
    cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim | exact (c rfl).elim | exact (d rfl).elim
  obtain ⟨s5,h5⟩ : ∃ s, s = step sumOp s4 := ⟨_,rfl⟩
  have span1 : s1.regs.get .rsi = addr a.span := by
    rw [h1,getOffsetStep p0.live]; exact span0
  have cap2 : s2.regs.get .rdi = addr a.cap := by
    rw [h2,getLengthStep p1.live]
    change s1.regs.get .rdi = _
    rw [h1,getOffsetStep p0.live]; exact cap0
  have off1 : s1.regs.get .rcx = pos m a := by
    rw [h1,getOffsetStep p0.live,Cpu.setRip_regs,setReg_q_same,p0.memory,span0,show addr a.span + 0 = addr a.span from BitVec.add_zero _]
    exact readSize_q_eq_ofNat_u64At _ _ _ h.memory (by have := he.spanFits; unfold Fits at this ⊢; omega)
  have len2 : s2.regs.get .rsi = len m a := by
    rw [h2,getLengthStep p1.live,Cpu.setRip_regs,setReg_q_same,p1.memory,span1,
      show addr a.span + 8 = addr (a.span+8) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ h.memory (by have := he.spanFits; unfold Fits at this ⊢; omega)
  have cap3 : s3.regs.get .rdi = bound m a := by
    rw [h3,getCapStep p2.live,Cpu.setRip_regs,setReg_q_same,p2.memory,cap2,
      show addr a.cap + 0 = addr a.cap from BitVec.add_zero _]
    exact readSize_q_eq_ofNat_u64At _ _ _ h.memory he.capFit
  have off4 : s4.regs.get .rcx = pos m a := by
    rw [h4,doReject _ p3.live]
    change s3.regs.get .rcx = _
    rw [h3,getCapStep p2.live]
    change s2.regs.get .rcx = _
    rw [h2,getLengthStep p1.live];exact off1
  have len4 : s4.regs.get .rsi = len m a := by
    rw [h4,doReject _ p3.live]
    change s3.regs.get .rsi = _
    rw [h3,getCapStep p2.live];exact len2
  have cap4 : s4.regs.get .rdi = bound m a := by rw [h4,doReject _ p3.live]; exact cap3
  have code4 : s4.regs.get .rax = 1 := by rw [h4,doReject _ p3.live];rfl
  have add := step_add_reg_op .q .rcx false (.reg .rsi) (len := 3) (show Live s4 from p4.live) rfl
  have p5 : At e s5 18 e.cpu.mem := by
    rw [h5,sumOp,add]
    refine p4.same (len := 3) p4.live rfl rfl ?_ ?_ rfl
    · intro g _ hg _ _
      cases g <;> first | rfl | exact (hg rfl).elim
    · simp [Flags.add,Flags.fromResult]
  have cap5 : s5.regs.get .rdi = bound m a := by rw [h5,sumOp,add];exact cap4
  have code5 : s5.regs.get .rax = 1 := by rw [h5,sumOp,add];exact code4
  let x := pos m a
  let y := len m a
  let z := bound m a
  have sum5 : s5.regs.get .rcx = x+y := by
    rw [h5,sumOp,add]
    simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]
    change s4.regs.get .rcx + s4.regs.get .rsi = _
    rw [off4,len4]
  have flag : Cc.b.eval s5.flags = decide (x+y < y) := by
    rw [h5,sumOp,add]
    change Cc.b.eval (Flags.add .q (s4.getReg .q .rcx) (s4.getReg .q .rsi) s4.flags) = _
    rw [ccCarry,getReg_q,getReg_q,off4,len4]
  obtain ⟨s6,h6⟩ : ∃ s, s = step (below 7) s5 := ⟨_,rfl⟩
  obtain ⟨p6,regs6⟩ := branch ha p5 7 h6 rfl (x+y < y) flag
  have code6 : s6.regs.get .rax = 1 := by rw [regs6]; exact code5
  have acc0 : accessOf getOffset s0 = [⟨false,addr a.span,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getOffset,Ea.addr,Ea.offset,span0]
  have acc1 : accessOf getLength s1 = [⟨false,addr (a.span+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getLength,Ea.addr,Ea.offset,span1,BitVec.ofNat_add]
  have acc2 : accessOf getCap s2 = [⟨false,addr a.cap,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getCap,Ea.addr,Ea.offset,cap2]
  rw [status_eq]
  unfold trace path
  by_cases wrap : x+y < y
  · rw [ite_eq_left wrap] at p6 ⊢
    have last := finish ha p6 (status := 1) (by rw [code6]; rfl)
    have w5 := prepend ha p5 (op := (below 7)) rfl (by decide) h6 rfl rfl rfl (items := []) rfl last
    have w4 := prepend ha p4 (op := sumOp) rfl (by decide) h5 rfl rfl rfl (items := []) rfl w5
    have w3 := prepend ha p3 (op := rejectCode) rfl (by decide) h4 rfl rfl rfl (items := []) rfl w4
    have w2 := prepend ha p2 (op := getCap) rfl (by decide) h3 rfl rfl rfl acc2 w3
    have w1 := prepend ha p1 (op := getLength) rfl (by decide) h2 rfl rfl rfl acc1 w2
    have w0 := prepend ha p0 (op := getOffset) rfl (by decide) h1 rfl rfl rfl acc0 w1
    exact w0
  rw [ite_eq_right wrap] at p6 ⊢
  obtain ⟨s7,h7⟩ : ∃ s, s = step cmpOp s6 := ⟨_,rfl⟩
  have cmp := step_cmp_reg_reg .q .rdi .rcx (len := 3) (show Live s6 from p6.live)
  have p7 : At e s7 23 e.cpu.mem := by
    rw [h7,cmpOp,cmp]
    exact p6.same (len := 3) p6.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have flag7 : Cc.b.eval s7.flags = decide (z < x+y) := by
    rw [h7,cmpOp,cmp]
    change Cc.b.eval (Flags.sub .q (s6.getReg .q .rdi) (s6.getReg .q .rcx) s6.flags) = _
    rw [ccBelow,getReg_q,getReg_q,regs6,cap5,sum5]
  obtain ⟨s8,h8⟩ : ∃ s, s = step (below 2) s7 := ⟨_,rfl⟩
  obtain ⟨p8,regs8⟩ := branch ha p7 2 h8 rfl (z < x+y) flag7
  have code8 : s8.regs.get .rax = 1 := by rw [regs8,h7,cmpOp,cmp];exact code6
  by_cases short : z < x+y
  · rw [ite_eq_left short] at p8 ⊢
    have last := finish ha p8 (status := 1) (by rw [code8];rfl)
    have w7 := prepend ha p7 (op := (below 2)) rfl (by decide) h8 rfl rfl rfl (items := []) rfl last
    have w6 := prepend ha p6 (op := cmpOp) rfl (by decide) h7 rfl rfl rfl (items := []) rfl w7
    have w5 := prepend ha p5 (op := (below 7)) rfl (by decide) h6 rfl rfl rfl (items := []) rfl w6
    have w4 := prepend ha p4 (op := sumOp) rfl (by decide) h5 rfl rfl rfl (items := []) rfl w5
    have w3 := prepend ha p3 (op := rejectCode) rfl (by decide) h4 rfl rfl rfl (items := []) rfl w4
    have w2 := prepend ha p2 (op := getCap) rfl (by decide) h3 rfl rfl rfl acc2 w3
    have w1 := prepend ha p1 (op := getLength) rfl (by decide) h2 rfl rfl rfl acc1 w2
    have w0 := prepend ha p0 (op := getOffset) rfl (by decide) h1 rfl rfl rfl acc0 w1
    exact w0
  · rw [ite_eq_right short] at p8 ⊢
    obtain ⟨s9,h9⟩ : ∃ s, s = step zeroStatus s8 := ⟨_,rfl⟩
    have hw := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s8 p8.live
    rw [← show s9 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s8 from h9] at hw
    obtain ⟨l9,m9,pc9,df9,v9,g9⟩ := hw
    have p9 : At e s9 27 e.cpu.mem := p8.same l9 pc9 m9 (fun j h _ _ _ => g9 j h) df9 (h9.symm ▸ zeroFP p8.live)
    have last := finish ha p9 (status := 0) (by rw [v9];rfl)
    have w8 := prepend ha p8 (op := zeroStatus) rfl (by decide) h9 rfl rfl rfl (items := []) rfl last
    have w7 := prepend ha p7 (op := (below 2)) rfl (by decide) h8 rfl rfl rfl (items := []) rfl w8
    have w6 := prepend ha p6 (op := cmpOp) rfl (by decide) h7 rfl rfl rfl (items := []) rfl w7
    have w5 := prepend ha p5 (op := (below 7)) rfl (by decide) h6 rfl rfl rfl (items := []) rfl w6
    have w4 := prepend ha p4 (op := sumOp) rfl (by decide) h5 rfl rfl rfl (items := []) rfl w5
    have w3 := prepend ha p3 (op := rejectCode) rfl (by decide) h4 rfl rfl rfl (items := []) rfl w4
    have w2 := prepend ha p2 (op := getCap) rfl (by decide) h3 rfl rfl rfl acc2 w3
    have w1 := prepend ha p1 (op := getLength) rfl (by decide) h2 rfl rfl rfl acc1 w2
    have w0 := prepend ha p0 (op := getOffset) rfl (by decide) h1 rfl rfl rfl acc0 w1
    exact w0

attribute [local irreducible] trace

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  simp only [accesses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact Or.inr (within_of_add he.spanFits (Nat.lt_trans (List.mem_range.mp hj) (by decide : 8 < 16)))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    have hj' : j < 8 := List.mem_range.mp hj
    apply Or.inr
    simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.spanFits (show 8+j < 16 by omega)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact Or.inl (within_of_add he.capFit (List.mem_range.mp hj))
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

theorem equal : spec.Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := execution e m a he ha
  have kept : f.mem.read = m := by rw [mem]; exact funext ha.2.memory
  refine ⟨⟨f, project e f (trace e m a), ⟨trace e m a, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := ⟨hs,kept⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => congrFun kept q
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by
              change stackUse e _ ≤ 8
              rw [stackExact hsp (by unfold trace; simp [observe])]
              exact Nat.le_refl _
            steps := by
              change (trace e m a).length ≤ 10
              unfold trace
              cases path m a <;> simp }, habi⟩

private theorem sameTrace {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (hp : SamePublic e₁ e₂) (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a := by
  unfold trace
  rw [hp.1,samePath he hm]

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, congrArg List.length (sameTrace he₁ hpub hm)⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.ProduceRoom.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameTrace he₁ hpub hm)

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x30000⟩
  let mem : Mem := (mkCodeMem base imageBytes).writeSize .q (addr args.cap) 88
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.cap)).set .rsi (addr args.span)).set .rsp 0x10008 }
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
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x30000 16 p)
        unfold Within
        omega
      · exact fun h => h.elim
    · exact fun _ h => h.elim

end Lantern.X86_64.ProduceRoom
