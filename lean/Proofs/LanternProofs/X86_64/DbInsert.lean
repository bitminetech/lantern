import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbInsert
import LanternModels.X86_64.lantern_db_insertImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.DbInsert

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbInsert Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_db_insert.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 5*a.count+12

private def roots : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 40 }), 4⟩
private def addBase : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def capacityLoad : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 48 }), 4⟩
private def decSize : Instr := ⟨.un .dec .q (.reg .r9), 3⟩
private def readKey : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private def maskOp : Instr := ⟨.bin .and .q (.reg .rax) (.reg .r9), 3⟩
private def inspectCell : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, index := some .rax, scale := .s8 }) (.imm 0), 5⟩
private def atEnd : Instr := ⟨.jcc .e 8, 2⟩
private def bump : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private def again : Instr := ⟨.jmp (.rel (-15)), 2⟩
private def readValue : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx }), 3⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .r8, index := some .rax, scale := .s8 }) (.reg .r9), 4⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, roots, [0x4c, 0x8b, 0x47, 0x28]),
   (4, addBase, [0x49, 0x01, 0xf8]),
   (7, capacityLoad, [0x4c, 0x8b, 0x4f, 0x30]),
   (11, decSize, [0x49, 0xff, 0xc9]),
   (14, readKey, [0x48, 0x8b, 0x06]),
   (17, maskOp, [0x4c, 0x21, 0xc8]),
   (20, inspectCell, [0x49, 0x83, 0x3c, 0xc0, 0x00]),
   (25, atEnd, [0x74, 0x08]),
   (27, bump, [0x48, 0xff, 0xc0]),
   (30, maskOp, [0x4c, 0x21, 0xc8]),
   (33, again, [0xeb, 0xf1]),
   (35, readValue, [0x4c, 0x8b, 0x0a]),
   (38, publish, [0x4d, 0x89, 0x0c, 0xc0]),
   (42, zeroStatus, [0x31, 0xc0]),
   (44, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 45 := by decide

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


private abbrev ptr (s : Cpu) := s.regs.get .r8 + s.regs.get .rax * 8

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (ptr s) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,ptr,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q,Scale.toVal,BitVec.mul_comm]

private theorem inspectStep {s : Cpu} (h : s.ms = none) :
    X86.step inspectCell s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (ptr s)) 0 s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,inspectCell,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,ptr,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_comm]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (m : Memory) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr (dest m a)) (addr v)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.mem = output e m a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within (dest m a) 8 q) : (output e m a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.destFit q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded imageBytes e.base (output e m a v) := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 45) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t n rest remaining) :
    Runs e m a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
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


private theorem done {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 45)
    (s : Cpu) (p : At e s i (output e m a v)) (zero : s.regs.get .rax = 0) :
    Runs e m a s v [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rdi ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory}
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .r9 = addr v) (outArg : ptr s = addr (dest m a)) :
    At e b (i+4) (output e m a v) ∧ accessOf publish s = [⟨true,addr (dest m a),8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 4 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_comm]
    rw [BitVec.mul_comm];exact outArg

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩



private def exitData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  [⟨false,addr a.value,8⟩,⟨true,addr (dest m a),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private def endLog (e : Env) : Log :=
  [(e.base+35,readValue),(e.base+38,publish),(e.base+42,zeroStatus),(e.base+44,returnInstr)]

private theorem rootsStep {s : Cpu} (h : s.ms = none) :
    X86.step roots s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,roots,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem capacityLoadStep {s : Cpu} (h : s.ms = none) :
    X86.step capacityLoad s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,capacityLoad,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem readKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step readKey s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem readValueStep {s : Cpu} (h : s.ms = none) :
    X86.step readValue s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readValue,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem addBaseStep {s : Cpu} (h : s.ms = none) :
    X86.step addBase s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8
        (s.regs.get .r8 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,addBase,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private theorem decSizeStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step decSize s) :
    At e b (i+3) e.cpu.mem ∧ b.regs.get .r9 = s.regs.get .r9 - 1 ∧
      (∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g) := by
  have live : Live s := h.live
  rw [hb,decSize,step_dec_reg .q .r9 live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ ?_ rfl,?_,?_⟩
  · intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  · simp [Flags.dec,Flags.fromResult]
  · simp [Value.writeView_q,getReg_q,Flags.subResult]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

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

private theorem maskOpStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step maskOp s) :
    At e b (i+3) e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax &&& s.regs.get .r9 ∧
      (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) := by
  have live : Live s := h.live
  rw [hb,maskOp,step_and_reg_reg .q .rax .r9 live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ ?_ rfl,?_,?_⟩
  · intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  · simp [Flags.logic,Flags.fromResult]
  · simp [Value.writeView_q,getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 33 e.cpu.mem) (ht : t = step again s) :
    At e t 20 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-15) = e.base + addr 20 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-15)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨20,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-15) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem location (a : Args) (i : Nat) (s : Cpu) (base : s.regs.get .r8 = addr (table a))
    (ix : s.regs.get .rax = addr i) : ptr s = addr (slot a i) := by
  rw [ptr,base,ix]
  change addr (table a) + addr i * addr 8 = _
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (S : At e s 35 e.cpu.mem)
    (pos : ptr s = addr (dest m a)) :
    Runs e m a s (u64At m a.value) (endLog e) (exitData e m a) := by
  have arg : s.regs.get .rdx = addr a.value :=
    (S.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨b,hb⟩ : ∃ b, b = step readValue s := ⟨_,rfl⟩
  have B : At e b 38 e.cpu.mem := by
    rw [hb,readValueStep S.live]
    refine S.same (len := 3) S.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  have val : b.regs.get .r9 = addr (u64At m a.value) := by
    rw [hb,readValueStep S.live,arg]
    rw [S.memory]
    simp [Cpu.setRip,Cpu.setReg,Value.writeView_q]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.valueFit
  have destB : ptr b = addr (dest m a) := by
    rw [hb,readValueStep S.live];exact pos
  have observeV : accessOf readValue s = [⟨false,addr a.value,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readValue,Ea.addr,Ea.offset,arg]
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag 38 _ b c B hc val destB
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha _ 44 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha _) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  have write := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear
  exact prepend ha S (loaded ha S) rfl (by decide) hb rfl rfl rfl observeV write


private def path (e : Env) : Nat → Log
  | 0 => (e.base+20,inspectCell)::(e.base+25,atEnd)::endLog e
  | n+1 => (e.base+20,inspectCell)::(e.base+25,atEnd)::(e.base+27,bump)::
      (e.base+30,maskOp)::(e.base+33,again)::path e n

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | i, 0 => ⟨false,addr (slot a (probe m a i)),8⟩ :: exitData e m a
  | i, n+1 => ⟨false,addr (slot a (probe m a i)),8⟩ :: items e m a (i+1) n

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ s, At e s 20 e.cpu.mem → s.regs.get .r8 = addr (table a) → s.regs.get .r9 = addr a.count - 1 →
    s.regs.get .rax = addr (probe m a i) → Runs e m a s (u64At m a.value) (path e n) (items e m a i n)

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 27 e.cpu.mem) (base : s.regs.get .r8 = addr (table a))
    (mask : s.regs.get .r9 = addr a.count - 1) (ix : s.regs.get .rax = addr (probe m a i)) :
    Runs e m a s (u64At m a.value)
      ((e.base+27,bump)::(e.base+30,maskOp)::(e.base+33,again)::path e n) (items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step bump s := ⟨_,rfl⟩
  obtain ⟨B,val,keep⟩ := bumpStep h hb
  obtain ⟨c,hc⟩ : ∃ c, c = step maskOp b := ⟨_,rfl⟩
  obtain ⟨C,v,k⟩ := maskOpStep B hc
  obtain ⟨d,hd⟩ : ∃ d, d = step again c := ⟨_,rfl⟩
  obtain ⟨D,r⟩ := back ha C hd
  have done := next d D (by rw [r,k _ (by decide),keep _ (by decide),base])
    (by rw [r,k _ (by decide),keep _ (by decide),mask])
    (by rw [r,v,val,keep _ (by decide),ix,mask,he.next])
  have t := prepend ha C (loaded ha C) rfl (by decide) hd rfl rfl rfl (items := []) rfl done
  have u := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl t
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl u

private theorem check {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (total : i+n = steps m a)
    (nextRun : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro s2 h2 base mask ix
  obtain ⟨s3,w2⟩ : ∃ t, t = step inspectCell s2 := ⟨_,rfl⟩
  have h3 : At e s3 25 e.cpu.mem := by
    rw [w2,inspectStep h2.live]
    exact h2.same (len := 5) h2.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have loc := location a _ s2 base ix
  have v : s2.mem.readSize .q (ptr s2) = addr (u64At m (slot a (probe m a i))) := by
    rw [loc,h2.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.slotFit (he.probeLt i))
  have obs2 : accessOf inspectCell s2 = [⟨false,addr (slot a (probe m a i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,inspectCell,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_comm]
    rw [BitVec.mul_comm];exact loc
  have flag : Cc.e.eval s3.flags = decide (i = steps m a) := by
    rw [w2,inspectStep h2.live,v]
    change Cc.e.eval (Flags.sub .q _ _ _) = _
    simp only [cc_eq,he.wordZero (by omega : i ≤ steps m a)]
  obtain ⟨s4,w3⟩ : ∃ t, t = step atEnd s3 := ⟨_,rfl⟩
  have fall : s3.rip + addr 2 = e.base + addr 27 := by rw [h3.pc,BitVec.add_assoc]; rfl
  have jump : s3.rip + addr 2 + 8 = e.base + addr 35 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s3.rip + addr 2 + 8) = true := by
    rw [jump]
    exact ((loaded ha h3).2 ⟨35,by rw [bodySize]; decide⟩).1
  have eq : s4 = {s3 with rip := if i = steps m a then e.base+addr 35 else e.base+addr 27} := by
    rw [w3,atEnd,step_jcc .e _ h3.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h4 : At e s4 (if i = steps m a then 35 else 27) e.cpu.mem := by
    rw [eq]
    refine ⟨h3.live,?_,h3.memory,h3.regs,h3.direction,h3.fp⟩
    split <;> rfl
  have regs : s4.regs = s3.regs := by rw [eq]
  have r4 : s4.regs = s2.regs := by rw [regs,w2,inspectStep h2.live];rfl
  cases n with
  | zero =>
    have last : i = steps m a := by omega
    rw [ite_eq_left last] at h4
    rw [path,items]
    have tail := finish he ha s4 h4 (by unfold dest ptr;rw [r4,← last];exact loc)
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 tail3
  | succ k =>
    have lt : i < steps m a := by omega
    rw [ite_eq_right (show i ≠ steps m a by omega)] at h4
    rw [path,items]
    have tail := advance he ha i k (nextRun k rfl) s4 h4 (by rw [r4,base]) (by rw [r4,mask]) (by rw [r4,ix])
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 tail3

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = steps m a) :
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
  (e.base+0,roots)::(e.base+4,addBase)::(e.base+7,capacityLoad)::(e.base+11,decSize)::
    (e.base+14,readKey)::(e.base+17,maskOp)::path e (steps m a)

def accesses (e : Env) (m : Memory) (a : Args) :=
  (⟨false,addr (a.db+40),8⟩ : DataAccess)::⟨false,addr (a.db+48),8⟩::⟨false,addr a.root,8⟩::
    items e m a 0 (steps m a)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (u64At m a.value) (trace e m a) (accesses e m a) := by
  have h0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have db : e.cpu.regs.get .rdi = addr a.db := ha.2.argValues 0 (by simp [argsList])
  have key : e.cpu.regs.get .rsi = addr a.root := ha.2.argValues 1 (by simp [argsList])
  have fits (n : Nat) (l : 40 ≤ n) (r : n ≤ 48) : Fits (a.db+n) 8 := by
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
  obtain ⟨s4,w3⟩ : ∃ t, t = step decSize s3 := ⟨_,rfl⟩
  obtain ⟨h4,val4,keep4⟩ := decSizeStep h3 w3
  obtain ⟨s5,w4⟩ : ∃ t, t = step readKey s4 := ⟨_,rfl⟩
  have h5 : At e s5 17 e.cpu.mem := by
    rw [w4,readKeyStep h4.live]
    refine h4.same (len := 3) h4.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s6,w5⟩ : ∃ t, t = step maskOp s5 := ⟨_,rfl⟩
  obtain ⟨h6,val6,keep6⟩ := maskOpStep h5 w5

  have db2 : s2.regs.get .rdi = addr a.db := by
    rw [w1,addBaseStep h1.live]
    change s1.regs.get .rdi = _
    rw [w0,rootsStep h0.live];exact db
  have root4 : s4.regs.get .rsi = addr a.root := (h4.regs _ (by decide) (by decide) (by decide) (by decide)).trans key
  have b1 : s1.regs.get .r8 = addr a.roots := by
    rw [w0,rootsStep h0.live,db]
    change e.cpu.mem.readSize .q (addr a.db + addr 40) = _
    rw [← BitVec.ofNat_add]
    rw [readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fits 40 (by decide) (by decide)),he.rootsEq]
  have b2 : s2.regs.get .r8 = addr (table a) := by
    rw [w1,addBaseStep h1.live]
    change s1.regs.get .r8 + s1.regs.get .rdi = _
    have db1 : s1.regs.get .rdi = addr a.db := by rw [w0,rootsStep h0.live]; exact db
    rw [b1,db1,BitVec.add_comm,← BitVec.ofNat_add]
  have b3 : s3.regs.get .r9 = addr a.count := by
    rw [w2,capacityLoadStep h2.live,db2,h2.memory]
    change e.cpu.mem.readSize .q (addr a.db + addr 48) = _
    rw [← BitVec.ofNat_add]
    rw [readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (fits 48 (by decide) (by decide)),he.countEq]
  have b5 : s5.regs.get .rax = addr (u64At m a.root) := by
    rw [w4,readKeyStep h4.live,root4,h4.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.rootWord
  have mask5 : s5.regs.get .r9 = addr a.count - 1 := by
    rw [w4,readKeyStep h4.live]
    change s4.regs.get .r9 = _
    rw [val4,b3]
  have base : s6.regs.get .r8 = addr (table a) := by
    rw [keep6 _ (by decide),w4,readKeyStep h4.live]
    change s4.regs.get .r8 = _
    rw [keep4 _ (by decide),w2,capacityLoadStep h2.live]
    exact b2
  have tail := loop he ha (steps m a) 0 (Nat.zero_add _) s6 h6 base
    (by rw [keep6 _ (by decide),mask5]) (by rw [val6,b5,mask5,he.first])
  have obs0 : accessOf roots e.cpu = [⟨false,addr (a.db+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,roots,Ea.addr,Ea.offset,db,BitVec.ofNat_add]
  have obs2 : accessOf capacityLoad s2 = [⟨false,addr (a.db+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,capacityLoad,Ea.addr,Ea.offset,db2,BitVec.ofNat_add]
  have obs4 : accessOf readKey s4 = [⟨false,addr (a.root),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readKey,Ea.addr,Ea.offset,root4,BitVec.ofNat_add]
  have t5 := prepend ha h5 (loaded ha h5) rfl (by decide) w5 rfl rfl rfl (items := []) rfl tail
  have t4 := prepend ha h4 (loaded ha h4) rfl (by decide) w4 rfl rfl rfl obs4 t5
  have t3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl t4
  have t2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 t3
  have t1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl (items := []) rfl t2
  exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 t1

private def allowed (e : Env) (m : Memory) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ ∀ j, j < x.bytes →
    if x.write then Within (dest m a) 8 (x.address+addr j) else Readable a (x.address+addr j)

private theorem accessOk (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (x : DataAccess) (hx : x ∈ accesses e m a) : allowed e m a x := by
  have rest (h : x ∈ exitData e m a) : allowed e m a x := by
    simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|h
    · exact Or.inr fun j hj => Or.inr (Or.inr (Or.inl (within_of_add he.valueFit hj)))
    · exact Or.inr fun j hj => within_of_add he.destFit hj
    · exact Or.inl h
  have aux (n i : Nat) (h : x ∈ items e m a i n) : allowed e m a x := by
    induction n generalizing i with
    | zero =>
      rw [items,List.mem_cons] at h
      rcases h with rfl|h
      · exact Or.inr fun j hj => he.slotWithin i _ (within_of_add (he.slotFit (he.probeLt i)) hj)
      · exact rest h
    | succ n ih =>
      rw [items,List.mem_cons] at h
      rcases h with rfl|h
      · exact Or.inr fun j hj => he.slotWithin i _ (within_of_add (he.slotFit (he.probeLt i)) hj)
      · exact ih (i+1) h
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact Or.inr fun j hj => Or.inl (within_of_add he.headFit (Nat.lt_trans hj (by decide : 8 < 16)))
  · refine Or.inr fun j hj => Or.inl ?_
    change j < 8 at hj
    simpa only [← BitVec.ofNat_add, Nat.add_assoc,show 40+(8+j) = 48+j by omega] using
      within_of_add he.headFit (by omega : 8+j < 16)
  · exact Or.inr fun j hj => Or.inr (Or.inl (within_of_add he.rootWord hj))
  · exact aux _ _ hx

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




private theorem pathSize (e : Env) (n : Nat) : (path e n).length = 5*n+6 := by
  induction n with
  | zero => simp [path,endLog]
  | succ n ih =>
    rw [path]
    simp only [List.length_cons,ih]
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    simp only [trace,stepBound,List.length_cons,pathSize]
    have eq := pathSize e (steps m a)
    have := he.stepsSpec.1
    omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have post : result m a (f.regs.get .rax).toNat f.mem.read := by
    rw [hs]
    apply he.writeResult
    rw [mem]
    exact (readLE_write8 e.cpu.mem (dest m a) (addr (u64At m a.value)) he.destFit).trans
      (Nat.mod_eq_of_lt (SeenSize.u64At_lt m _))
  refine ⟨{ result := post
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := u64At m a.value) he q hq,ha.2.memory]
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

  obtain ⟨same,size⟩ := positionsAgree he hm
  have d : dest m₁ a = dest m₂ a := by rw [dest,dest,same,size]
  have log (n : Nat) : path e₁ n = path e₂ n := by
    induction n with
    | zero => simp only [path,endLog,hp.1]
    | succ n ih => simp only [path,hp.1,ih]
  have aux (n i : Nat) : items e₁ m₁ a i n = items e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [items,exitData,hp.2.2.2.2.2.1,same,d]
    | succ n ih => simp only [items,same,ih]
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

abbrev ControlTrace : Prop := Lantern.Reference.DbInsert.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 72, 64, 1⟩
  let mem : Mem := (((mkCodeMem base imageBytes).write 0x20060 64).write 0x20068 1).write 0x30000 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.db)).set .rsi (addr args.root)).set .rdx (addr args.value)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel) | exact ⟨0,rfl⟩ | exact ⟨0,by decide,rfl⟩
  have loc : dest mem.read args = 0x20078 := by
    have h := ent.probeLt (steps mem.read args)
    change probe mem.read args (steps mem.read args) < 1 at h
    rw [dest,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]
    rfl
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
        rw [bodySize]; bv_omega
      · change ¬Readable args p; simp only [Readable,args,Within,table]; omega
      · change ¬Within (dest mem.read args) 8 p;rw [loc]; unfold Within; omega
    · intro p hp
      change Within (dest mem.read args) 8 p at hp
      rw [loc] at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.DbInsert
