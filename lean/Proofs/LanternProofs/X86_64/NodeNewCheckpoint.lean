import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeNewCheckpoint
import LanternModels.X86_64.lantern_node_new_checkpointImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeNewCheckpoint

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeNewCheckpoint Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_new_checkpoint.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 7*a.count+20

private def roots : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 80 }), 4⟩
private def addBase : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def capacityLoad : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 88 }), 4⟩
private def cmpSize : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
private def atEnd : Instr := ⟨.jcc .e 15, 2⟩
private def inspectCell : Instr := ⟨.bin .cmp .q (.mem { base := some .r8 }) (.imm (-1)), 4⟩
private def vacancy : Instr := ⟨.jcc .e 16, 2⟩
private def movePtr : Instr := ⟨.bin .add .q (.reg .r8) (.imm 48), 4⟩
private def bump : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private def again : Instr := ⟨.jmp (.rel (-20)), 2⟩
private def incCount : Instr := ⟨.un .inc .q (.reg .r9), 3⟩
private def setCount : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 88 }) (.reg .r9), 4⟩
private def setIndex : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def clear0 : Instr := ⟨.mov .q (.mem { base := some .r8, disp := 0 }) (.reg .rax), 3⟩
private def clear1 : Instr := ⟨.mov .q (.mem { base := some .r8, disp := 8 }) (.reg .rax), 4⟩
private def clear2 : Instr := ⟨.mov .q (.mem { base := some .r8, disp := 16 }) (.reg .rax), 4⟩
private def clear3 : Instr := ⟨.mov .q (.mem { base := some .r8, disp := 24 }) (.reg .rax), 4⟩
private def clear4 : Instr := ⟨.mov .q (.mem { base := some .r8, disp := 32 }) (.reg .rax), 4⟩
private def clear5 : Instr := ⟨.mov .q (.mem { base := some .r8, disp := 40 }) (.reg .rax), 4⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, roots, [0x4c, 0x8b, 0x47, 0x50]),
   (4, addBase, [0x49, 0x01, 0xf8]),
   (7, capacityLoad, [0x4c, 0x8b, 0x4f, 0x58]),
   (11, zeroStatus, [0x31, 0xc0]),
   (13, cmpSize, [0x4c, 0x39, 0xc8]),
   (16, atEnd, [0x74, 0x0f]),
   (18, inspectCell, [0x49, 0x83, 0x38, 0xff]),
   (22, vacancy, [0x74, 0x10]),
   (24, movePtr, [0x49, 0x83, 0xc0, 0x30]),
   (28, bump, [0x48, 0xff, 0xc0]),
   (31, again, [0xeb, 0xec]),
   (33, incCount, [0x49, 0xff, 0xc1]),
   (36, setCount, [0x4c, 0x89, 0x4f, 0x58]),
   (40, setIndex, [0x48, 0x89, 0x06]),
   (43, zeroStatus, [0x31, 0xc0]),
   (45, clear0, [0x49, 0x89, 0x00]),
   (48, clear1, [0x49, 0x89, 0x40, 0x08]),
   (52, clear2, [0x49, 0x89, 0x40, 0x10]),
   (56, clear3, [0x49, 0x89, 0x40, 0x18]),
   (60, clear4, [0x49, 0x89, 0x40, 0x20]),
   (64, clear5, [0x49, 0x89, 0x40, 0x28]),
   (68, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 69 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 => (regs g hg hc hd he8).trans (h.regs g hg hc hd he8),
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

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ (spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬spec.writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem afterStore {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable m a p → mem.read p = m p) :
    bytesLoaded imageBytes e.base mem := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 69) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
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
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 69)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (zero : s.regs.get .rax = 0)
    (ok : result m a Status.OK mem.read ∧ (∀ q, ¬Writable m a q → mem.read q = m q)) :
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rdi ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore ha ok.2) p.pc op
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded


private def writeWord (base src : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr d}) (.reg src),len⟩

private theorem writeStep {s : Cpu} (h : s.ms = none) (base src : GPR) (d len : Nat) :
    step (writeWord base src d len) s = (s.writeMem .q (s.regs.get base + addr d)
      (s.regs.get src)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q]
  <;> rfl

private theorem write {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {s : Cpu} {i : Nat} (h : At e s i s.mem) (frame : Frame m a s.mem.read)
    (base src : GPR) (d len p v : Nat) (fit : Fits p 8) (bound : v < 2^64)
    (ptr : s.regs.get base + addr d = addr p) (val : s.regs.get src = addr v)
    (op : instrAt i = some (writeWord base src d len)) (room : i+len ≤ 69)
    {rest : Log} {remaining : List DataAccess}
    (next : ∀ t : Cpu, At e t (i+len) t.mem → t.regs = s.regs →
      Lantern.Reference.NodeNewCheckpoint.Store s.mem.read t.mem.read p v → Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,writeWord base src d len)::rest)
      (⟨true,addr p,8⟩::remaining) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step (writeWord base src d len) s := ⟨_,rfl⟩
  have T : At e t (i+len) t.mem := by
    rw [ht,writeStep h.live]
    refine ⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩
    change s.rip + addr len = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have eq : t.mem = s.mem.writeSize .q (addr p) (addr v) := by
    rw [ht,writeStep h.live,ptr,val]; rfl
  have tail := next t T (by rw [ht,writeStep h.live];rfl) (by
    rw [eq]
    exact ⟨⟨bound,(readLE_write8 s.mem p (addr v) fit).trans (Nat.mod_eq_of_lt bound)⟩,
      writeSize_q_unchanged s.mem _ _ fit⟩)
  refine prepend ha h (afterStore ha frame) op room ht rfl rfl rfl
    (items := [⟨true,addr p,8⟩]) ?_ tail
  simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,ptr]

private theorem rootsStep {s : Cpu} (h : s.ms = none) :
    X86.step roots s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 80))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,roots,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem capacityLoadStep {s : Cpu} (h : s.ms = none) :
    X86.step capacityLoad s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + 88))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,capacityLoad,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem addBaseStep {s : Cpu} (h : s.ms = none) :
    X86.step addBase s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8
        (s.regs.get .r8 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,addBase,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private theorem bumpStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step bump s) :
    At e b (i+3) e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 ∧
      (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) := by
  have live : Live s := h.live
  rw [hb,bump,step_inc_reg .q .rax live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ ?_ rfl,?_,?_⟩
  · intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  · simp [Flags.inc,Flags.fromResult]
  · simp [Value.writeView_q,getReg_q,Flags.addResult]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem incCountStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step incCount s) :
    At e b (i+3) e.cpu.mem ∧ b.regs.get .r9 = s.regs.get .r9 + 1 ∧
      (∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g) := by
  have live : Live s := h.live
  rw [hb,incCount,step_inc_reg .q .r9 live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ ?_ rfl,?_,?_⟩
  · intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  · simp [Flags.inc,Flags.fromResult]
  · simp [Value.writeView_q,getReg_q,Flags.addResult]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 31 e.cpu.mem) (ht : t = step again s) :
    At e t 13 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-20) = e.base + addr 13 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-20)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨13,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-20) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem inspectStep {s : Cpu} (h : s.ms = none) :
    X86.step inspectCell s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8)) (-1) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,inspectCell,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_comm]


private theorem compareStep {s : Cpu} (h : s.ms = none) :
    step cmpSize s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpSize,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset]

private theorem movePtrStep {s : Cpu} (h : s.ms = none) :
    X86.step movePtr s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) 48 s.flags)).setReg .q .r8
        (s.regs.get .r8 + 48)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,movePtr,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]


private def finishLog (e : Env) : Log :=
  [(e.base+40,setIndex),(e.base+43,zeroStatus),(e.base+45,clear0),(e.base+48,clear1),
    (e.base+52,clear2),(e.base+56,clear3),(e.base+60,clear4),(e.base+64,clear5),(e.base+68,returnInstr)]

private def finishData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨true,addr (dest m a),8⟩,⟨true,addr (dest m a+8),8⟩,
    ⟨true,addr (dest m a+16),8⟩,⟨true,addr (dest m a+24),8⟩,⟨true,addr (dest m a+32),8⟩,
    ⟨true,addr (dest m a+40),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem clearOne {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i n : Nat} {s : Cpu} (h : At e s i s.mem) (c : Clearing m a n true s.mem.read)
    (base : s.regs.get .r8 = addr (dest m a)) (zero : s.regs.get .rax = 0)
    (len : Nat) (hn : n < 6) (op : instrAt i = some (writeWord .r8 .rax (n*8) len)) (room : i+len ≤ 69)
    {rest : Log} {remaining : List DataAccess}
    (next : ∀ t : Cpu, At e t (i+len) t.mem → Clearing m a (n+1) true t.mem.read →
      t.regs.get .r8 = addr (dest m a) → t.regs.get .rax = 0 → Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,writeWord .r8 .rax (n*8) len)::rest)
      (⟨true,addr (dest m a+n*8),8⟩::remaining) := by
  refine write ha h c.frame .r8 .rax (n*8) len _ 0 (he.wordFit (by omega)) (by decide)
    (by rw [base,← BitVec.ofNat_add]) zero op room ?_
  intro t H r st
  exact next t H (c.next he hn st) (by rw [r,base]) (by rw [r,zero])

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} (h : At e s 40 s.mem) (c : Clearing m a 0 false s.mem.read)
    (base : s.regs.get .r8 = addr (dest m a)) (ix : s.regs.get .rax = addr (index m a)) :
    Runs e m a s (finishLog e) (finishData e m a) := by
  have out : s.regs.get .rsi = addr a.out :=
    (h.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  have lt : index m a < 2^64 := by have := he.countBound;have := bound m a;omega
  refine write ha h c.frame .rsi .rax 0 3 _ _ he.outFit lt
    (by rw [out];exact BitVec.add_zero _) ix rfl (by decide) ?_
  intro t T keep st
  have ct := c.publish he (by decide) st
  obtain ⟨s0,w⟩ : ∃ s0, s0 = step zeroStatus t := ⟨_,rfl⟩
  obtain ⟨H,Z0⟩ := zeroed T w
  have B0 : s0.regs.get .r8 = addr (dest m a) := by
    obtain ⟨_,_,_,_,_,r⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 t T.live
    rw [w,show (step zeroStatus t).regs.get .r8 = t.regs.get .r8 from r .r8 (by decide),keep,base]
  have C0 : Clearing m a 0 true s0.mem.read := H.memory.symm ▸ ct
  have H0 : At e s0 45 s0.mem := ⟨H.live,H.pc,rfl,H.regs,H.direction,H.fp⟩
  refine prepend ha T (afterStore ha ct.frame) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine clearOne he ha H0 C0 B0 Z0 3 (by decide) rfl (by decide) ?_
  intro s1 H1 C1 B1 Z1
  refine clearOne he ha H1 C1 B1 Z1 4 (by decide) rfl (by decide) ?_
  intro s2 H2 C2 B2 Z2
  refine clearOne he ha H2 C2 B2 Z2 4 (by decide) rfl (by decide) ?_
  intro s3 H3 C3 B3 Z3
  refine clearOne he ha H3 C3 B3 Z3 4 (by decide) rfl (by decide) ?_
  intro s4 H4 C4 B4 Z4
  refine clearOne he ha H4 C4 B4 Z4 4 (by decide) rfl (by decide) ?_
  intro s5 H5 C5 B5 Z5
  refine clearOne he ha H5 C5 B5 Z5 4 (by decide) rfl (by decide) ?_
  intro s6 H6 C6 _ Z6
  exact done ha 68 rfl (by decide) s6 H6 Z6 ⟨C6.done,C6.frame⟩

private theorem appendSlot {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} (h : At e s 33 e.cpu.mem) (last : index m a = a.count)
    (base : s.regs.get .r8 = addr (dest m a)) (ix : s.regs.get .rax = addr (index m a))
    (size : s.regs.get .r9 = addr a.count) (node : s.regs.get .rdi = addr a.node) :
    Runs e m a s ((e.base+33,incCount)::(e.base+36,setCount)::finishLog e)
      (⟨true,addr (countPtr a),8⟩::finishData e m a) := by
  obtain ⟨b,w⟩ : ∃ b, b = step incCount s := ⟨_,rfl⟩
  obtain ⟨B,val,k⟩ := incCountStep h w
  have H : At e b 36 b.mem := ⟨B.live,B.pc,rfl,B.regs,B.direction,B.fp⟩
  have eq : ∀ q, b.mem.read q = m q := by rw [B.memory];exact ha.2.memory
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine write ha H (fun q _ => eq q) .rdi .r9 88 4 _ _ he.countFit he.countBound
    (by rw [k _ (by decide),node];exact (BitVec.ofNat_add ..).symm)
    (by rw [val,size];exact (BitVec.ofNat_add ..).symm) rfl (by decide) ?_
  intro t T regs st
  exact finish he ha T (extend last eq st) (by rw [regs,k _ (by decide),base])
    (by rw [regs,k _ (by decide),ix])


private def path (e : Env) (a : Args) : Nat → Nat → Log
  | i, 0 => (e.base+13,cmpSize)::(e.base+16,atEnd)::
      (if i = a.count then (e.base+33,incCount)::(e.base+36,setCount)::finishLog e
       else (e.base+18,inspectCell)::(e.base+22,vacancy)::finishLog e)
  | i, n+1 => (e.base+13,cmpSize)::(e.base+16,atEnd)::(e.base+18,inspectCell)::(e.base+22,vacancy)::
      (e.base+24,movePtr)::(e.base+28,bump)::(e.base+31,again)::path e a (i+1) n

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | i, 0 => (if i = a.count then ⟨true,addr (countPtr a),8⟩ else ⟨false,addr (row a i),8⟩) :: finishData e m a
  | i, n+1 => ⟨false,addr (row a i),8⟩ :: items e m a (i+1) n

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ s, At e s 13 e.cpu.mem → s.regs.get .r8 = addr (row a i) → s.regs.get .r9 = addr a.count →
    s.regs.get .rax = addr i → s.regs.get .rdi = addr a.node →
    Runs e m a s (path e a i n) (items e m a i n)

private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 24 e.cpu.mem) (ptr : s.regs.get .r8 = addr (row a i))
    (size : s.regs.get .r9 = addr a.count) (ix : s.regs.get .rax = addr i)
    (node : s.regs.get .rdi = addr a.node) :
    Runs e m a s ((e.base+24,movePtr)::(e.base+28,bump)::(e.base+31,again)::path e a (i+1) n)
      (items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step movePtr s := ⟨_,rfl⟩
  have B : At e b 28 e.cpu.mem := by
    rw [hb,movePtrStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨c,hc⟩ : ∃ c, c = step bump b := ⟨_,rfl⟩
  obtain ⟨C,v,k⟩ := bumpStep B hc
  obtain ⟨d,hd⟩ : ∃ d, d = step again c := ⟨_,rfl⟩
  obtain ⟨D,r⟩ := back ha C hd
  have tail := next d D
    (by rw [r,k _ (by decide),hb,movePtrStep h.live];exact (congrArg (· + 48) ptr).trans (nextRow a i))
    (by rw [r,k _ (by decide),hb,movePtrStep h.live];exact size)
    (by rw [r,v,hb,movePtrStep h.live];change s.regs.get .rax + 1 = _;rw [ix];exact (BitVec.ofNat_add ..).symm)
    (by rw [r,k _ (by decide),hb,movePtrStep h.live];exact node)
  have t := prepend ha C (loaded ha C) rfl (by decide) hd rfl rfl rfl (items := []) rfl tail
  have u := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl t
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl u


private theorem probe {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (total : i+n = index m a) (lt : i < a.count)
    (nextRun : ∀ k, n = k+1 → Chain e m a (i+1) k)
    (s2 : Cpu) (h2 : At e s2 18 e.cpu.mem) (base : s2.regs.get .r8 = addr (row a i))
    (size : s2.regs.get .r9 = addr a.count) (ix : s2.regs.get .rax = addr i)
    (node : s2.regs.get .rdi = addr a.node) :
    Runs e m a s2 ((e.base+18,inspectCell)::(e.base+22,vacancy)::
      (match n with
        | 0 => finishLog e
        | k+1 => (e.base+24,movePtr)::(e.base+28,bump)::(e.base+31,again)::path e a (i+1) k))
      (items e m a i n) := by
  obtain ⟨s3,w2⟩ : ∃ t, t = step inspectCell s2 := ⟨_,rfl⟩
  have h3 : At e s3 22 e.cpu.mem := by
    rw [w2,inspectStep h2.live]
    exact h2.same (len := 4) h2.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have v : s2.mem.readSize .q (s2.regs.get .r8) = addr (u64At m (row a i)) := by
    rw [base,h2.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.nextFit lt)
  have obs2 : accessOf inspectCell s2 = [⟨false,addr (row a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,inspectCell,Ea.addr,Ea.offset,base]
  have flag : Cc.e.eval s3.flags = decide (i = index m a) := by
    rw [w2,inspectStep h2.live,v]
    change Cc.e.eval (Flags.sub .q _ _ _) = _
    simp only [cc_eq,marker (by omega : i ≤ index m a) lt]
  obtain ⟨s4,w3⟩ : ∃ t, t = step vacancy s3 := ⟨_,rfl⟩
  have fall : s3.rip + addr 2 = e.base + addr 24 := by rw [h3.pc,BitVec.add_assoc]; rfl
  have jump : s3.rip + addr 2 + 16 = e.base + addr 40 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s3.rip + addr 2 + 16) = true := by
    rw [jump]
    exact ((loaded ha h3).2 ⟨40,by rw [bodySize]; decide⟩).1
  have eq : s4 = {s3 with rip := if i = index m a then e.base+addr 40 else e.base+addr 24} := by
    rw [w3,vacancy,step_jcc .e _ h3.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h4 : At e s4 (if i = index m a then 40 else 24) e.cpu.mem := by
    rw [eq]
    refine ⟨h3.live,?_,h3.memory,h3.regs,h3.direction,h3.fp⟩
    split <;> rfl
  have regs : s4.regs = s3.regs := by rw [eq]
  have r4 : s4.regs = s2.regs := by rw [regs,w2,inspectStep h2.live];rfl
  cases n with
  | zero =>
    have last : i = index m a := by omega
    rw [ite_eq_left last] at h4
    rw [items,ite_eq_right (Nat.ne_of_lt lt)]
    have H : At e s4 40 s4.mem := ⟨h4.live,h4.pc,rfl,h4.regs,h4.direction,h4.fp⟩
    have tail := finish he ha H (reuse he (by omega) (by rw [h4.memory];exact ha.2.memory))
      (by rw [r4,base,last];rfl) (by rw [r4,ix,last])
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 tail3
  | succ k =>
    rw [ite_eq_right (show i ≠ index m a by omega)] at h4
    rw [items]
    have tail := advance ha i k (nextRun k rfl) s4 h4 (by rw [r4,base]) (by rw [r4,size])
      (by rw [r4,ix]) (by rw [r4,node])
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 tail3

private theorem check {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (total : i+n = index m a)
    (nextRun : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro s2 h2 base size ix node
  obtain ⟨s3,w2⟩ : ∃ t, t = step cmpSize s2 := ⟨_,rfl⟩
  have h3 : At e s3 16 e.cpu.mem := by
    rw [w2,compareStep h2.live]
    exact h2.same (len := 3) h2.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have le := bound m a
  have lim := he.countBound
  have eqi : addr i = addr a.count ↔ i = a.count := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : a.count < 2^64)]
  have flag : Cc.e.eval s3.flags = decide (i = a.count) := by
    rw [w2,compareStep h2.live,ix,size]
    change Cc.e.eval (Flags.sub .q _ _ _) = _
    simp only [cc_eq,eqi]
  obtain ⟨s4,w3⟩ : ∃ t, t = step atEnd s3 := ⟨_,rfl⟩
  have fall : s3.rip + addr 2 = e.base + addr 18 := by rw [h3.pc,BitVec.add_assoc]; rfl
  have jump : s3.rip + addr 2 + 15 = e.base + addr 33 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s3.rip + addr 2 + 15) = true := by
    rw [jump]
    exact ((loaded ha h3).2 ⟨33,by rw [bodySize]; decide⟩).1
  have eq : s4 = {s3 with rip := if i = a.count then e.base+addr 33 else e.base+addr 18} := by
    rw [w3,atEnd,step_jcc .e _ h3.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h4 : At e s4 (if i = a.count then 33 else 18) e.cpu.mem := by
    rw [eq]
    refine ⟨h3.live,?_,h3.memory,h3.regs,h3.direction,h3.fp⟩
    split <;> rfl
  have regs : s4.regs = s3.regs := by rw [eq]
  have r4 : s4.regs = s2.regs := by rw [regs,w2,compareStep h2.live];rfl
  by_cases endCount : i = a.count
  · rw [ite_eq_left endCount] at h4
    rw [show n = 0 by omega,path,items,ite_eq_left endCount,ite_eq_left endCount]
    have last : i = index m a := by omega
    have tail := appendSlot he ha h4 (by omega) (by rw [r4,base,last];rfl)
      (by rw [r4,ix,last]) (by rw [r4,size]) (by rw [r4,node])
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl (items := []) rfl tail3
  rw [ite_eq_right endCount] at h4
  have tail := probe he ha i n total (by omega) nextRun _ h4 (by rw [r4,base]) (by rw [r4,size])
    (by rw [r4,ix]) (by rw [r4,node])
  have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
  have all := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl (items := []) rfl tail3
  cases n with
  | zero => rw [path,ite_eq_right endCount];exact all
  | succ k => exact all

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = index m a) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check he ha i 0 total (by intro k hk;omega)
  | succ k ih =>
    apply check he ha i (k+1) total
    intro j eq
    have : j = k := by omega
    subst j
    exact ih (i+1) (by omega)


def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+0,roots)::(e.base+4,addBase)::(e.base+7,capacityLoad)::(e.base+11,zeroStatus)::
    path e a 0 (index m a)

def accesses (e : Env) (m : Memory) (a : Args) :=
  (⟨false,addr (a.node+80),8⟩ : DataAccess)::⟨false,addr (countPtr a),8⟩::
    items e m a 0 (index m a)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have h0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have db : e.cpu.regs.get .rdi = addr a.node := ha.2.argValues 0 (by simp [argsList])
  have fits (n : Nat) (l : 80 ≤ n) (r : n ≤ 88) : Fits (a.node+n) 8 := by
    have := he.headFit
    unfold Fits at *
    omega
  obtain ⟨s1,w0⟩ : ∃ t, t = step roots e.cpu := ⟨_,rfl⟩
  have h1 : At e s1 4 e.cpu.mem := by
    rw [w0,rootsStep h0.live]
    refine h0.same (len := 4) h0.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s2,w1⟩ : ∃ t, t = step addBase s1 := ⟨_,rfl⟩
  have h2 : At e s2 7 e.cpu.mem := by
    rw [w1,addBaseStep h1.live]
    refine h1.same (len := 3) h1.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s3,w2⟩ : ∃ t, t = step capacityLoad s2 := ⟨_,rfl⟩
  have h3 : At e s3 11 e.cpu.mem := by
    rw [w2,capacityLoadStep h2.live]
    refine h2.same (len := 4) h2.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  have db2 : s2.regs.get .rdi = addr a.node := by
    rw [w1,addBaseStep h1.live]
    change s1.regs.get .rdi = _
    rw [w0,rootsStep h0.live];exact db
  have b1 : s1.regs.get .r8 = addr a.rows := by
    rw [w0,rootsStep h0.live,db]
    change e.cpu.mem.readSize .q (addr a.node + addr 80) = _
    rw [← BitVec.ofNat_add]
    rw [readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fits 80 (by decide) (by decide)),he.offsetEq]
  have b2 : s2.regs.get .r8 = addr (table a) := by
    rw [w1,addBaseStep h1.live]
    change s1.regs.get .r8 + s1.regs.get .rdi = _
    have db1 : s1.regs.get .rdi = addr a.node := by rw [w0,rootsStep h0.live]; exact db
    rw [b1,db1,BitVec.add_comm,← BitVec.ofNat_add]
  have b3 : s3.regs.get .r9 = addr a.count := by
    rw [w2,capacityLoadStep h2.live,db2,h2.memory]
    change e.cpu.mem.readSize .q (addr a.node + addr 88) = _
    rw [← BitVec.ofNat_add]
    rw [readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fits 88 (by decide) (by decide))];exact congrArg addr he.countEq
  have obs0 : accessOf roots e.cpu = [⟨false,addr (a.node+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,roots,Ea.addr,Ea.offset,db,BitVec.ofNat_add]
  have obs2 : accessOf capacityLoad s2 = [⟨false,addr (a.node+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,capacityLoad,Ea.addr,Ea.offset,db2,BitVec.ofNat_add]
  obtain ⟨s4,w3⟩ : ∃ t, t = step zeroStatus s3 := ⟨_,rfl⟩
  obtain ⟨h4,zero⟩ := zeroed h3 w3
  have keep (g : GPR) (hg : g ≠ .rax) : s4.regs.get g = s3.regs.get g := by
    obtain ⟨_,_,_,_,_,r⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s3 h3.live
    rw [w3];exact r _ hg
  have tail := loop he ha (index m a) 0 (Nat.zero_add _) s4 h4
    (by rw [keep _ (by decide),w2,capacityLoadStep h2.live];exact b2)
    (by rw [keep _ (by decide),b3]) zero
    (by rw [keep _ (by decide),w2,capacityLoadStep h2.live];exact db2)
  have t3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
  have t2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 t3
  have t1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl (items := []) rfl t2
  exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 t1

private def allowed (e : Env) (m : Memory) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ ∀ j, j < x.bytes →
    if x.write then Writable m a (x.address+addr j) else Readable a (x.address+addr j)

private theorem accessOk (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (x : DataAccess) (hx : x ∈ accesses e m a) : allowed e m a x := by
  have ok (d : Nat) (hd : d+8 ≤ 48) : allowed e m a ⟨true,addr (dest m a+d),8⟩ :=
    Or.inr fun _ hj => writeRow hd _ (within_of_add (he.wordFit hd) hj)
  have rest (h : x ∈ finishData e m a) : allowed e m a x := by
    simp only [finishData,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
    · exact Or.inr fun _ hj => Or.inr (Or.inr (within_of_add he.outFit hj))
    · exact ok 0 (by decide)
    · exact ok 8 (by decide)
    · exact ok 16 (by decide)
    · exact ok 24 (by decide)
    · exact ok 32 (by decide)
    · exact ok 40 (by decide)
    · exact Or.inl h
  have aux (n i : Nat) (le : i+n ≤ a.count) (h : x ∈ items e m a i n) : allowed e m a x := by
    induction n generalizing i with
    | zero =>
      rw [items,List.mem_cons] at h
      rcases h with rfl|h
      · split
        · exact Or.inr fun _ hj => Or.inl (within_of_add he.countFit hj)
        · have lt : i < a.count := by omega
          exact Or.inr fun _ hj => readRow lt _ (within_of_add (he.nextFit lt) hj)
      · exact rest h
    | succ n ih =>
      rw [items,List.mem_cons] at h
      rcases h with rfl|h
      · have lt : i < a.count := by omega
        exact Or.inr fun _ hj => readRow lt _ (within_of_add (he.nextFit lt) hj)
      · exact ih (i+1) (by omega) h
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact Or.inr fun j hj => Or.inl (within_of_add he.headFit (Nat.lt_trans hj (by decide : 8 < 16)))
  · refine Or.inr fun j hj => Or.inl ?_
    change Within (a.node+80) 16 (addr (countPtr a) + BitVec.ofNat 64 j)
    have h := within_of_add he.countFit (show j < 8 from hj)
    unfold Within countPtr at *
    omega
  · exact aux _ _ (by have := bound m a;omega) hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases accessOk e m a he x hraw with rfl|ok
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact ok j (List.mem_range.mp hj)

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem pathSize (e : Env) (a : Args) (i n : Nat) : (path e a i n).length = 7*n+13 := by
  induction n generalizing i with
  | zero => rw [path];split <;> rfl
  | succ n ih =>
    rw [path]
    simp only [List.length_cons,ih]
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    simp only [trace,stepBound,List.length_cons,pathSize]
    have eq := pathSize e a 0 (index m a)
    have := bound m a
    omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := mem.1
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => mem.2 q hq
            rollback := fun hn _ _ => (hn hs).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp]; exact Nat.le_refl _
    cases ht : tr.map Prod.snd with
    | nil => contradiction
    | cons => simp [observe]
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have size := positionsAgree he hm
  have d : dest m₁ a = dest m₂ a := by rw [dest,dest,size]
  have log (n i : Nat) : path e₁ a i n = path e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [path,finishLog,hp.1]
    | succ n ih => simp only [path,hp.1,ih]
  have aux (n i : Nat) : items e₁ m₁ a i n = items e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [items,finishData,hp.2.2.2.2.2.1,d]
    | succ n ih => simp only [items,ih]
  simp only [trace,accesses,size,hp.1,log,aux,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeNewCheckpoint.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x30000, 176, 128, 0, 176⟩
  let mem : Mem := ((mkCodeMem base imageBytes).write 0x20088 128).write 0x20098 176
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.node)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel) | exact Or.inl (by decide)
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
      · change ¬Readable args p; simp only [Readable,args,Within,table]; omega
      · change ¬Writable mem.read args p
        simp only [Writable,args,Within,countPtr,dest,index,search,row,table];omega
    · intro p hp
      change Writable mem.read args p at hp
      simp only [Writable,args,Within,countPtr,dest,index,search,row,table] at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeNewCheckpoint
