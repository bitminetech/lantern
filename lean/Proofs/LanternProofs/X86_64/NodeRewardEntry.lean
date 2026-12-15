import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeRewardEntry
import LanternModels.X86_64.lantern_node_reward_entryImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeRewardEntry

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeRewardEntry Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_reward_entry.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 8*a.count+24



private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def atEnd : Instr := ⟨.jcc .ae 18, 2⟩
private def readKey : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private def testKey : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
private def found : Instr := ⟨.jcc .e 47, 2⟩
private def shiftRow : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 24), 4⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-24)), 2⟩
private def indexKey : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
private def checkLength : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def badIndex : Instr := ⟨.jcc .ae 42, 2⟩
private def readBalance : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx, index := some .r8, scale := .s8 }), 4⟩
private def setKey : Instr := ⟨.mov .q (.mem { base := some .rdi }) (.reg .r8), 3⟩
private def setBalance : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 8 }) (.reg .r9), 4⟩
private def setMember : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 16 }) (.imm 0), 8⟩
private def copyOrdinal : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def increment : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩
private def joinOut : Instr := ⟨.jmp (.rel 4), 2⟩
private def readCount : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
private def publishCount : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 8 }) (.reg .r8), 4⟩
private def failStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 56), 5⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, countCmp, [0x48, 0x3b, 0x46, 0x10]),
   (6, atEnd, [0x73, 0x12]),
   (8, readKey, [0x4c, 0x8b, 0x07]),
   (11, testKey, [0x4c, 0x3b, 0x06]),
   (14, found, [0x74, 0x2f]),
   (16, shiftRow, [0x48, 0x83, 0xc7, 0x18]),
   (20, bump, [0x48, 0x83, 0xc0, 0x01]),
   (24, again, [0xeb, 0xe8]),
   (26, indexKey, [0x4c, 0x8b, 0x06]),
   (29, checkLength, [0x4c, 0x3b, 0x46, 0x08]),
   (33, badIndex, [0x73, 0x2a]),
   (35, readBalance, [0x4e, 0x8b, 0x0c, 0xc2]),
   (39, setKey, [0x4c, 0x89, 0x07]),
   (42, setBalance, [0x4c, 0x89, 0x4f, 0x08]),
   (46, setMember, [0x48, 0xc7, 0x47, 0x10, 0x00, 0x00, 0x00, 0x00]),
   (54, copyOrdinal, [0x49, 0x89, 0xc0]),
   (57, increment, [0x49, 0x83, 0xc0, 0x01]),
   (61, joinOut, [0xeb, 0x04]),
   (63, readCount, [0x4c, 0x8b, 0x46, 0x10]),
   (67, publish, [0x48, 0x89, 0x01]),
   (70, publishCount, [0x4c, 0x89, 0x41, 0x08]),
   (74, zeroStatus, [0x31, 0xc0]),
   (76, returnInstr, [0xc3]),
   (77, failStatus, [0xb8, 0x38, 0x00, 0x00, 0x00]),
   (82, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 83 := by decide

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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a v (f.regs.get .rax).toNat f.mem.read ∧
    machine.returned e f ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded imageBytes e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded imageBytes e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 83) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t n rest remaining) :
    Runs e m a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 83)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded imageBytes e.base mem)
    (ok : Post m a v (s.regs.get .rax).toNat mem.read) :
    Runs e m a s v [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.frame he _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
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
  have post : Post m a v (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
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


private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q ((s.regs.get .rsi) + 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem readKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step readKey s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem testKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step testKey s = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.mem.readSize .q (s.regs.get .rsi)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem indexKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step indexKey s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,indexKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem checkLengthStep {s : Cpu} (h : s.ms = none) :
    X86.step checkLength s = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.mem.readSize .q ((s.regs.get .rsi) + 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,checkLength,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem readBalanceStep {s : Cpu} (h : s.ms = none) :
    X86.step readBalance s = (s.setReg .q .r9 (s.mem.readSize .q ((s.regs.get .rdx) + (s.regs.get .r8) * 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readBalance,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem setKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step setKey s = (s.writeMem .q (s.regs.get .rdi) (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem setBalanceStep {s : Cpu} (h : s.ms = none) :
    X86.step setBalance s = (s.writeMem .q ((s.regs.get .rdi) + 8) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setBalance,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem setMemberStep {s : Cpu} (h : s.ms = none) :
    X86.step setMember s = (s.writeMem .q ((s.regs.get .rdi) + 16) 0).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setMember,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem copyOrdinalStep {s : Cpu} (h : s.ms = none) :
    X86.step copyOrdinal s = (s.setReg .q .r8 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,copyOrdinal,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem readCountStep {s : Cpu} (h : s.ms = none) :
    X86.step readCount s = (s.setReg .q .r8 (s.mem.readSize .q ((s.regs.get .rsi) + 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readCount,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem publishStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publish,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem publishCountStep {s : Cpu} (h : s.ms = none) :
    X86.step publishCount s = (s.writeMem .q ((s.regs.get .rcx) + 8) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publishCount,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem failStatusStep {s : Cpu} (h : s.ms = none) :
    X86.step failStatus s = (s.setReg .d .rax (Value.trunc .d 56)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,failStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem bumpStep {s b : Cpu} {e : Env} (h : At e s 20 e.cpu.mem)
    (hb : b = step bump s) :
    At e b 24 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 ∧ b.regs.get .rdi = s.regs.get .rdi := by
  have live : Live s := h.live
  rw [hb,bump,step_add_reg_op .q .rax false (.imm 1) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]



private theorem shiftStep {s b : Cpu} {e : Env} (h : At e s 16 e.cpu.mem)
    (hb : b = step shiftRow s) :
    At e b 20 e.cpu.mem ∧ b.regs.get .rdi = s.regs.get .rdi +
      24 ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb,shiftRow,step_add_reg_op .q .rdi false _ live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset]

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 24 e.cpu.mem) (ht : t = step again s) :
    At e t 2 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-24) = e.base + addr 2 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-24)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨2,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-24) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private def endLog (e : Env) : Log :=
  [(e.base+addr 67,publish), (e.base+addr 70,publishCount), (e.base+addr 74,zeroStatus), (e.base+addr 76,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s : Cpu) {mem : Mem} (h : At e s 67 mem) (codeOK : bytesLoaded imageBytes e.base mem)
    (i n : Nat) (hi : i < 2^64) (hn : n < 2^64) (ix : s.regs.get .rax = addr i)
    (count : s.regs.get .r8 = addr n)
    (endOK : ∀ f g, Write mem.read a.out i f → Write f (a.out+8) n g → Post m a i Status.OK g) :
    Runs e m a s i (endLog e) (exitData e a) := by
  have out : s.regs.get .rcx = addr a.out :=
    (h.regs .rcx (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  have hf := he.outFits
  unfold Fits at hf
  obtain ⟨codeB,w⟩ := write ha codeOK a.out i (by unfold Fits;omega) hi
    (fun q hq => Or.inr (by unfold Within at *;omega))
  obtain ⟨codeC,v⟩ := write ha codeB (a.out+8) n (by unfold Fits;omega) hn
    (fun q hq => Or.inr (by unfold Within at *;omega))
  obtain ⟨b,hb⟩ : ∃ b, b = step publish s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step publishCount b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩

  have B : At e b 70 (mem.writeSize .q (addr a.out) (addr i)) := by
    rw [hb,publishStep h.live]
    refine ⟨h.live,?_,?_,h.regs,h.direction,h.fp⟩
    · change s.rip + addr 3 = _
      rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change s.mem.writeSize .q _ _ = _
      rw [h.memory,out,ix]
  have atOut : b.regs.get .rcx + 8 = addr (a.out+8) := by
    rw [hb,publishStep h.live]
    change s.regs.get .rcx + 8 = _
    rw [out];exact (BitVec.ofNat_add ..).symm
  have C : At e c 74 ((mem.writeSize .q (addr a.out) (addr i)).writeSize .q (addr (a.out+8)) (addr n)) := by
    rw [hc,publishCountStep B.live]
    refine ⟨B.live,?_,?_,B.regs,B.direction,B.fp⟩
    · change b.rip + addr 4 = _
      rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change b.mem.writeSize .q _ _ = _
      have val : b.regs.get .r8 = addr n := by rw [hb,publishStep h.live];exact count
      rw [B.memory,atOut,val]
  have o1 : accessOf publish s = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,out]
  have o2 : accessOf publishCount b = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publishCount,Ea.addr,Ea.offset]
    exact atOut
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha i 76 rfl (by decide) d D codeC (by rw [z];exact endOK _ _ w v)
  have rest74 := prepend ha C (C.memory.symm ▸ codeC) rfl (by decide) hd rfl rfl rfl (items := []) rfl last
  have rest70 := prepend ha B (B.memory.symm ▸ codeB) rfl (by decide) hc rfl rfl rfl o2 rest74
  have rest67 := prepend ha h (h.memory.symm ▸ codeOK) rfl (by decide) hb rfl rfl rfl o1 rest70
  exact rest67


private def absentPath (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 26,indexKey) :: (e.base+addr 29,checkLength) :: (e.base+addr 33,badIndex) ::
  (if valid m a then
    (e.base+addr 35,readBalance) :: (e.base+addr 39,setKey) :: (e.base+addr 42,setBalance) :: (e.base+addr 46,setMember) :: (e.base+addr 54,copyOrdinal) :: (e.base+addr 57,increment) :: (e.base+addr 61,joinOut) :: endLog e
   else [(e.base+addr 77,failStatus), (e.base+addr 82,returnInstr)])

private def absentData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.query,8⟩ :: ⟨false,addr (a.query+8),8⟩ ::
  (if valid m a then
    ⟨false,addr (balanceAt m a),8⟩ :: ⟨true,addr (slot a),8⟩ ::
    ⟨true,addr (slot a+8),8⟩ :: ⟨true,addr (slot a+16),8⟩ :: exitData e a
   else [⟨false,e.cpu.regs.get .rsp,8⟩])

private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+addr 2,countCmp) :: (e.base+addr 6,atEnd) :: absentPath e m a
  | i, n+1 =>
    (e.base+addr 2,countCmp) :: (e.base+addr 6,atEnd) :: (e.base+addr 8,readKey) :: (e.base+addr 11,testKey) :: (e.base+addr 14,found) ::
    (if hit m a i then (e.base+addr 63,readCount) :: endLog e else
      (e.base+addr 16,shiftRow) :: (e.base+addr 20,bump) :: (e.base+addr 24,again) :: path e m a (i+1) n)

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (a.query+16),8⟩ :: absentData e m a
  | i, n+1 =>
    ⟨false,addr (a.query+16),8⟩ :: ⟨false,addr (atIndex a i),8⟩ :: ⟨false,addr a.query,8⟩ ::
    (if hit m a i then ⟨false,addr (a.query+16),8⟩ :: exitData e a else
      items e m a (i+1) n)

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 2 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    Runs e m a s (search m a i n) (path e m a i n) (items e m a i n)


private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n) (s : Cpu) (h : At e s 16 e.cpu.mem)
    (ix : s.regs.get .rax = addr i) (row : s.regs.get .rdi = addr (atIndex a i)) :
    Runs e m a s (search m a (i+1) n)
      ((e.base+addr 16,shiftRow) :: (e.base+addr 20,bump) :: (e.base+addr 24,again) :: path e m a (i+1) n)
      (items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step shiftRow s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step bump b := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step again c := ⟨_,rfl⟩
  obtain ⟨B,p,keep⟩ := shiftStep h hb
  obtain ⟨C,inc,p'⟩ := bumpStep B hc
  obtain ⟨T,regs⟩ := back ha C ht
  have tail := next t T (by rw [regs,inc,keep,ix];exact (BitVec.ofNat_add ..).symm)
    (by rw [regs,p',p,row,← nextIndex];exact (BitVec.ofNat_add ..).symm)
  have rest24 := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
  have rest20 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl rest24
  have rest16 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest20
  exact rest16


private theorem foundKey {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (lt : i < a.count) (s : Cpu) (h : At e s 63 e.cpu.mem)
    (ix : s.regs.get .rax = addr i) :
    Runs e m a s i ((e.base+addr 63,readCount) :: endLog e) (⟨false,addr (a.query+16),8⟩ :: exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step readCount s := ⟨_,rfl⟩
  have q := query ha h
  have loc : s.regs.get .rsi + 16 = addr (a.query+16) := by rw [q];exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi + 16) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+16) 8 by have := he.queryFit;unfold Fits at this ⊢;omega)
  have B : At e b 67 e.cpu.mem := by
    rw [hb,readCountStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have obs : accessOf readCount s = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readCount,Ea.addr,Ea.offset]
    exact loc
  have bound := countBound he
  have tail := finish he ha b B (ha.1.loaded ▸ ha.2.loaded) i a.count (by omega) (by omega)
    (by rw [hb,readCountStep h.live];exact ix)
    (by rw [hb,readCountStep h.live,val];rfl)
    (by intro f g w v;rw [show e.cpu.mem.read = m from funext ha.2.memory] at w;exact postHit he lt w v)
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail


private theorem addEntry {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : valid m a) (s : Cpu) (h : At e s 35 e.cpu.mem)
    (ix : s.regs.get .rax = addr a.count) (row : s.regs.get .rdi = addr (slot a))
    (key : s.regs.get .r8 = addr (wanted m a)) :
    Runs e m a s a.count ((e.base+addr 35,readBalance) :: (e.base+addr 39,setKey) :: (e.base+addr 42,setBalance) :: (e.base+addr 46,setMember) :: (e.base+addr 54,copyOrdinal) :: (e.base+addr 57,increment) :: (e.base+addr 61,joinOut) :: endLog e)
      (⟨false,addr (balanceAt m a),8⟩ :: ⟨true,addr (slot a),8⟩ ::
       ⟨true,addr (slot a+8),8⟩ :: ⟨true,addr (slot a+16),8⟩ :: exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step readBalance s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step setKey b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step setBalance c := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step setMember d := ⟨_,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g, g = step copyOrdinal f := ⟨_,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u, u = step increment g := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step joinOut u := ⟨_,rfl⟩
  have tableFit := he.tableFit
  unfold Fits at tableFit
  have hl : a.table ≤ slot a := Nat.le_add_right _ _
  have upper : slot a + 24 ≤ a.table + extent a := by
    have := fitAt he (Nat.le_refl _)
    unfold slot atIndex
    omega
  have base : s.regs.get .rdx = addr a.balances :=
    (h.regs .rdx (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  have loc : s.regs.get .rdx + s.regs.get .r8 * 8 = addr (balanceAt m a) := by
    rw [base,key,show (8 : Val) = addr 8 by rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    <;> rfl
  have val : s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r8 * 8) = addr (balance m a).toNat := by
    rw [loc,h.memory,balanceEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (balanceAt m a) 8 by
        have := he.balancesFit;unfold Fits at this ⊢;unfold valid at ok;unfold balanceAt;omega)
  have B : At e b 39 e.cpu.mem := by
    rw [hb,readBalanceStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have amount : b.regs.get .r9 = addr (balance m a).toNat := by rw [hb,readBalanceStep h.live,val];rfl
  have rowB : b.regs.get .rdi = addr (slot a) := by rw [hb,readBalanceStep h.live];exact row
  have keyB : b.regs.get .r8 = addr (wanted m a) := by rw [hb,readBalanceStep h.live];exact key
  have o35 : accessOf readBalance s = [⟨false,addr (balanceAt m a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readBalance,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    exact loc
  have codeB : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let memC := e.cpu.mem.writeSize .q (addr (slot a)) (addr (wanted m a))
  obtain ⟨codeC,w39⟩ := write ha codeB (slot a) (wanted m a) (by unfold Fits;omega) (by rw [wantedEq];exact SeenSize.u64At_lt _ _)
    (fun q hq => Or.inl (by unfold Within at *;omega))
  have loc39 : b.regs.get .rdi = addr (slot a) := by
    exact rowB
  have C : At e c 42 memC := by
    rw [hc,setKeyStep B.live]
    refine ⟨B.live,?_,?_,B.regs,B.direction,B.fp⟩
    · change b.rip + addr 3 = _
      rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change b.mem.writeSize .q _ _ = _
      rw [B.memory,loc39,keyB]
      <;> rfl
  have o39 : accessOf setKey b = [⟨true,addr (slot a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,setKey,Ea.addr,Ea.offset]
    exact loc39
  let memD := memC.writeSize .q (addr (slot a+8)) (addr ((balance m a).toNat))
  obtain ⟨codeD,w42⟩ := write ha codeC (slot a+8) ((balance m a).toNat) (by unfold Fits;omega) (by rw [balanceEq];exact SeenSize.u64At_lt _ _)
    (fun q hq => Or.inl (by unfold Within at *;omega))
  have loc42 : c.regs.get .rdi + 8 = addr (slot a+8) := by
    rw [hc,setKeyStep B.live]
    change b.regs.get .rdi + 8 = _
    rw [rowB];exact (BitVec.ofNat_add ..).symm
  have amountC : c.regs.get .r9 = addr (balance m a).toNat := by rw [hc,setKeyStep B.live];exact amount
  have D : At e d 46 memD := by
    rw [hd,setBalanceStep C.live]
    refine ⟨C.live,?_,?_,C.regs,C.direction,C.fp⟩
    · change c.rip + addr 4 = _
      rw [C.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change c.mem.writeSize .q _ _ = _
      rw [C.memory,loc42,amountC]
      <;> rfl
  have o42 : accessOf setBalance c = [⟨true,addr (slot a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,setBalance,Ea.addr,Ea.offset]
    exact loc42
  let memF := memD.writeSize .q (addr (slot a+16)) (addr (0))
  obtain ⟨codeF,w46⟩ := write ha codeD (slot a+16) (0) (by unfold Fits;omega) (by decide)
    (fun q hq => Or.inl (by unfold Within at *;omega))
  have loc46 : d.regs.get .rdi + 16 = addr (slot a+16) := by
    rw [hd,setBalanceStep C.live,hc,setKeyStep B.live]
    change b.regs.get .rdi + 16 = _
    rw [rowB];exact (BitVec.ofNat_add ..).symm
  have F : At e f 54 memF := by
    rw [hf,setMemberStep D.live]
    refine ⟨D.live,?_,?_,D.regs,D.direction,D.fp⟩
    · change d.rip + addr 8 = _
      rw [D.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change d.mem.writeSize .q _ _ = _
      rw [D.memory,loc46]
      <;> rfl
  have o46 : accessOf setMember d = [⟨true,addr (slot a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,setMember,Ea.addr,Ea.offset]
    exact loc46
  have ordinal : f.regs.get .rax = addr a.count := by
    rw [hf,setMemberStep D.live,hd,setBalanceStep C.live,hc,setKeyStep B.live,hb,readBalanceStep h.live]
    exact ix
  have G : At e g 57 memF := by
    rw [hg,copyOrdinalStep F.live]
    refine F.same (len := 3) F.live rfl rfl ?_ rfl rfl
    intro j _ _ _ hj
    cases j <;> first | rfl | exact (hj rfl).elim
  have inc := step_add_reg_op (len := 4) .q .r8 false (.imm 1) (show Live g from G.live) (by rfl)
  have U : At e u 61 memF := by
    rw [hu,increment,inc]
    refine G.same (len := 4) G.live rfl rfl ?_ ?_ rfl
    · intro j _ _ _ hj
      cases j <;> first | rfl | exact (hj rfl).elim
    · simp [Flags.add,Flags.fromResult]
  have n : u.regs.get .r8 = addr (a.count+1) := by
    have get : g.regs.get .r8 = addr a.count := by rw [hg,copyOrdinalStep F.live,ordinal];rfl
    rw [hu,increment,inc]
    simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,get]
    <;> exact (BitVec.ofNat_add ..).symm
  have jump : u.rip + addr 2 + 4 = e.base + addr 67 := by
    rw [U.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (u.rip + addr 2 + 4) = true := by
    rw [jump]; exact (codeF.2 ⟨67,by rw [bodySize]; decide⟩).1
  have T : At e t 67 memF := by
    rw [ht,joinOut,step_jmp_rel 4 U.live canon]
    exact ⟨U.live,jump,U.memory,U.regs,U.direction,U.fp⟩
  have ixT : t.regs.get .rax = addr a.count := by
    rw [ht,joinOut,step_jmp_rel 4 U.live canon,hu,increment,inc,hg,copyOrdinalStep F.live]
    exact ordinal
  have nT : t.regs.get .r8 = addr (a.count+1) := by
    rw [ht,joinOut,step_jmp_rel 4 U.live canon];exact n
  have bound := countBound he
  rw [show e.cpu.mem.read = m from funext ha.2.memory] at w39
  have tail := finish he ha t T codeF a.count (a.count+1) (by omega) bound ixT nT
    (fun _ _ => postAppend he ok w39 w42 w46)
  have rest61 := prepend ha U (U.memory.symm ▸ codeF) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
  have rest57 := prepend ha G (G.memory.symm ▸ codeF) rfl (by decide) hu rfl rfl rfl (items := []) rfl rest61
  have rest54 := prepend ha F (F.memory.symm ▸ codeF) rfl (by decide) hg rfl rfl rfl (items := []) rfl rest57
  have rest46 := prepend ha D (D.memory.symm ▸ codeD) rfl (by decide) hf rfl rfl rfl o46 rest54
  have rest42 := prepend ha C (C.memory.symm ▸ codeC) rfl (by decide) hd rfl rfl rfl o42 rest46
  have rest39 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o39 rest42
  have rest35 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o35 rest39
  exact rest35


private theorem reject {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (bad : ¬ valid m a) (s : Cpu) (h : At e s 77 e.cpu.mem) :
    Runs e m a s a.count ([(e.base+addr 77,failStatus), (e.base+addr 82,returnInstr)]) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨b,hb⟩ : ∃ b, b = step failStatus s := ⟨_,rfl⟩
  have B : At e b 82 e.cpu.mem := by
    rw [hb,failStatusStep h.live]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have status : (b.regs.get .rax).toNat = invalid := by rw [hb,failStatusStep h.live];rfl
  have tail := done he ha a.count 82 rfl (by decide) b B (ha.1.loaded ▸ ha.2.loaded)
    (by rw [status,show e.cpu.mem.read = m from funext ha.2.memory];exact postMiss m a bad)
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s : Cpu) (h : At e s 26 e.cpu.mem) (ix : s.regs.get .rax = addr a.count)
    (row : s.regs.get .rdi = addr (slot a)) :
    Runs e m a s a.count (absentPath e m a) (absentData e m a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step indexKey s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step checkLength b := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step badIndex c := ⟨_,rfl⟩
  have B : At e b 29 e.cpu.mem := by
    rw [hb,indexKeyStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 33 e.cpu.mem := by
    rw [hc,checkLengthStep B.live]
    exact B.same (len := 4) B.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have val : b.regs.get .r8 = addr (u64At m a.query) := by
    have read : s.mem.readSize .q (s.regs.get .rsi) = addr (u64At m a.query) := by
      rw [h.memory,query ha h]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
        (show Fits a.query 8 by
          have := he.queryFit;unfold Fits at *;omega)
    rw [hb,indexKeyStep h.live,read];rfl
  have loc : b.regs.get .rsi + 8 = addr (a.query+8) := by
    rw [query ha B];exact (BitVec.ofNat_add ..).symm
  have right : b.mem.readSize .q (b.regs.get .rsi + 8) = addr (u64At m (a.query+8)) := by
    rw [loc,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+8) 8 by have := he.queryFit;unfold Fits at this ⊢;omega)
  have flag : Cc.ae.eval c.flags = decide (¬valid m a) := by
    rw [hc,checkLengthStep B.live,val,right]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    have len : (addr (u64At m (a.query+8))).toNat = a.length := (NodeRewardEntry.word _ _).trans he.lengthEq
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,len,NodeRewardEntry.word,
      valid,wantedEq,decide_eq_true_eq]
  have fall : c.rip + addr 2 = e.base + addr 35 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 42 = e.base + addr 77 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 42) = true := by
    rw [jump];exact ((loaded ha C).2 ⟨77,by rw [bodySize];decide⟩).1
  have eq : t = {c with rip := if ¬valid m a then e.base+addr 77 else e.base+addr 35} := by
    rw [ht,badIndex,step_jcc .ae _ C.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if ¬valid m a then 77 else 35) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,C.fp⟩
    · split <;> rfl
  have index : t.regs.get .rax = addr a.count := by
    rw [eq,hc,checkLengthStep B.live,hb,indexKeyStep h.live];exact ix
  have entry : t.regs.get .rdi = addr (slot a) := by
    rw [eq,hc,checkLengthStep B.live,hb,indexKeyStep h.live];exact row
  have o1 : accessOf indexKey s = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,indexKey,Ea.addr,Ea.offset,query ha h]
  have o2 : accessOf checkLength b = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,checkLength,Ea.addr,Ea.offset]
    exact loc
  unfold absentPath absentData
  by_cases ok : valid m a
  · rw [ite_eq_right (fun h => h ok)] at T
    rw [ite_eq_left ok,ite_eq_left ok]
    have key : t.regs.get .r8 = addr (wanted m a) := by
      rw [eq,hc,checkLengthStep B.live,wantedEq];exact val
    have tail := addEntry he ha ok t T index entry key
    have rest33 := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
    have rest29 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o2 rest33
    have rest26 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o1 rest29
    exact rest26

  · rw [ite_eq_left ok] at T
    rw [ite_eq_right ok,ite_eq_right ok]
    have tail := reject he ha ok t T
    have rest33 := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
    have rest29 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o2 rest33
    have rest26 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o1 rest29
    exact rest26

private theorem compare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 8 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) :
    Runs e m a s (search m a i (n+1))
      ((e.base+addr 8,readKey) :: (e.base+addr 11,testKey) :: (e.base+addr 14,found) ::
        (if hit m a i then (e.base+addr 63,readCount) :: endLog e else
          (e.base+addr 16,shiftRow) :: (e.base+addr 20,bump) :: (e.base+addr 24,again) :: path e m a (i+1) n))
      (⟨false,addr (atIndex a i),8⟩ :: ⟨false,addr a.query,8⟩ ::
        (if hit m a i then ⟨false,addr (a.query+16),8⟩ :: exitData e a else items e m a (i+1) n)) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step readKey s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step testKey b := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step found c := ⟨_,rfl⟩
  have B : At e b 11 e.cpu.mem := by
    rw [hb,readKeyStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 14 e.cpu.mem := by
    rw [hc,testKeyStep B.live]
    exact B.same (len := 3) B.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have val : b.regs.get .r8 = addr (u64At m (atIndex a i)) := by
    have read : s.mem.readSize .q (s.regs.get .rdi) = addr (u64At m (atIndex a i)) := by
      rw [h.memory,row]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
        (show Fits (atIndex a i) 8 by
          have := fitAt he (Nat.le_of_lt lt);have := he.tableFit;unfold Fits at *;unfold atIndex;omega)
    rw [hb,readKeyStep h.live,read];rfl
  have loc : b.regs.get .rsi = addr a.query := by
    exact query ha B
  have right : b.mem.readSize .q (b.regs.get .rsi) = addr (u64At m a.query) := by
    rw [loc,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits a.query 8 by have := he.queryFit;unfold Fits at this ⊢;omega)
  have flag : Cc.e.eval c.flags = decide (hit m a i) := by
    rw [hc,testKeyStep B.live,val,right]
    change Cc.e.eval (Flags.sub .q (addr (u64At m (atIndex a i))) (addr (u64At m a.query)) b.flags) = _
    rw [cc_eq]
    simp only [← BitVec.toNat_inj,NodeRewardEntry.word,hit]
  have fall : c.rip + addr 2 = e.base + addr 16 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 47 = e.base + addr 63 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 47) = true := by
    rw [jump];exact ((loaded ha C).2 ⟨63,by rw [bodySize];decide⟩).1
  have eq : t = {c with rip := if hit m a i then e.base+addr 63 else e.base+addr 16} := by
    rw [ht,found,step_jcc .e _ C.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if hit m a i then 63 else 16) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,C.fp⟩
    · split <;> rfl
  have index : t.regs.get .rax = addr i := by
    rw [eq,hc,testKeyStep B.live,hb,readKeyStep h.live];exact ix
  have entry : t.regs.get .rdi = addr (atIndex a i) := by
    rw [eq,hc,testKeyStep B.live,hb,readKeyStep h.live];exact row
  have o1 : accessOf readKey s = [⟨false,addr (atIndex a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readKey,Ea.addr,Ea.offset,row]
  have o2 : accessOf testKey b = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testKey,Ea.addr,Ea.offset]
    exact loc
  rw [more]
  by_cases same : hit m a i
  · rw [ite_eq_left same] at T
    rw [ite_eq_left same,ite_eq_left same,ite_eq_left same]
    have tail := foundKey he ha i lt t T index
    have rest14 := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
    have rest11 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o2 rest14
    have rest8 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o1 rest11
    exact rest8

  · rw [ite_eq_right same] at T
    rw [ite_eq_right same,ite_eq_right same,ite_eq_right same]
    have tail := advance ha i n next t T index entry
    have rest14 := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
    have rest11 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o2 rest14
    have rest8 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o1 rest11
    exact rest8

private theorem checkCount {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (le : i ≤ a.count) (s b t : Cpu) (h : At e s 2 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (hb : b = step countCmp s) (ht : t = step atEnd b) :
    At e b 6 e.cpu.mem ∧ At e t (if a.count ≤ i then 26 else 8) e.cpu.mem ∧
    t.regs = s.regs ∧ accessOf countCmp s = [⟨false,addr (a.query+16),8⟩] := by
  have B : At e b 6 e.cpu.mem := by
    rw [hb,countCmpStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rsi + 16 = addr (a.query+16) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi+16) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+16) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ae.eval b.flags = decide (a.count ≤ i) := by
    rw [hb,countCmpStep h.live,ix,val]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    have bound := countBound he
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.count < 2^64),Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.not_lt,decide_eq_true_eq]
  have fall : b.rip + addr 2 = e.base + addr 8 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 18 = e.base + addr 26 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 18) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨26,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ i then e.base+addr 26 else e.base+addr 8} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ i then 26 else 8) e.cpu.mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  refine ⟨B,T,?_,?_⟩
  · rw [eq,hb,countCmpStep h.live]; rfl
  · simp [accessOf,dataAccesses,operandAccess,countCmp,Ea.addr,Ea.offset]
    exact loc

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s h ix row
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_left (by omega : a.count ≤ i)] at T
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (miss he ha t T (by rw [regs,ix,show i = a.count by omega]) (by rw [regs,row,show i = a.count by omega];rfl))
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  | succ n ih =>
    intro s h ix row
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at T
    have rest := compare he ha i n (by omega) (ih (i+1) (by omega)) t T (by rw [regs,ix]) (by rw [regs,row])
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
    rw [path,items]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,zeroStatus) :: path e m a 0 a.count

def accesses (e : Env) (m : Memory) (a : Args) := items e m a 0 a.count

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus e.cpu := ⟨_,rfl⟩
  obtain ⟨B,zero⟩ := zeroed h hb
  have row : b.regs.get .rdi = addr (atIndex a 0) := by
    obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 e.cpu h.live
    rw [hb,show (step zeroStatus e.cpu).regs.get .rdi = e.cpu.regs.get .rdi from regs .rdi (by decide)]
    simp only [atIndex,Nat.zero_mul,Nat.add_zero]
    exact ha.2.argValues 0 (by simp [argsList])
  have tail := loop he ha a.count 0 (Nat.zero_add _) b B zero row
  rw [ref_eq]
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private inductive Allowed (a : Args) : DataAccess → Prop
  | out (d : Nat) (ok : d+8 ≤ 16) : Allowed a ⟨true,addr (a.out+d),8⟩
  | row (d : Nat) (ok : d+8 ≤ extent a) : Allowed a ⟨false,addr (a.table+d),8⟩
  | query (d : Nat) (ok : d+8 ≤ 24) : Allowed a ⟨false,addr (a.query+d),8⟩
  | bal (d : Nat) (ok : d+8 ≤ a.length*8) : Allowed a ⟨false,addr (a.balances+d),8⟩
  | update (d : Nat) (ok : d+8 ≤ extent a) : Allowed a ⟨true,addr (a.table+d),8⟩


private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (k d : Nat) (fit : d+k ≤ a.count) (x : DataAccess) (h : x ∈ items e m a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ Allowed a x := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ Allowed a x := by
    simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|hret
    · exact .inr (.out 0 (by decide))
    · exact .inr (.out 8 (by decide))
    · exact .inl hret
  induction k generalizing d with
  | zero =>
    rw [items,List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr (.query 16 (by decide))
    simp only [absentData,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact .inr (.query 0 (by decide))
    · exact .inr (.query 8 (by decide))
    split at h
    · rename_i ok
      have step (j : Nat) (lim : j+8 ≤ 24) : Allowed a ⟨true,addr (slot a+j),8⟩ := by
        have := fitAt he (Nat.le_refl _)
        unfold slot atIndex
        rw [Nat.add_assoc]
        exact .update _ (by omega)
      simp only [List.mem_cons] at h
      rcases h with rfl|rfl|rfl|rfl|h
      · exact .inr (.bal (wanted m a*8) (by unfold valid at ok;omega))
      · exact .inr (step 0 (by decide))
      · exact .inr (step 8 (by decide))
      · exact .inr (step 16 (by decide))
      · exact exit h
    · exact .inl (List.mem_singleton.mp h)
  | succ k ih =>
    simp only [items,List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact .inr (.query 16 (by decide))
    · exact .inr (.row (d*24) (by have := fitAt he (by omega : d ≤ a.count);omega))
    · exact .inr (.query 0 (by decide))
    split at h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr (.query 16 (by decide))
      · exact exit h
    · exact ih (d+1) (by omega) h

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


  rcases allowed e m a he a.count 0 (by omega) x hraw with rfl | ok
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  cases ok with
  | out d fit =>
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.outFits (by omega : d+j < 16))
  | row d fit =>
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < extent a))
  | query d fit =>
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 24)))
  | bal d fit =>
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.balancesFit (by omega : d+j < a.length*8)))
  | update d fit =>
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < extent a))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 8*n+23 := by
  induction n generalizing i with
  | zero => rw [path];unfold absentPath;split <;> simp [endLog]
  | succ n ih =>
    rw [path]
    split
    · simp [endLog]
    · simp only [List.length_cons]
      have := ih (i+1)
      omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (pathSize e m a a.count 0)
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := hs
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hs.frame he q hq
            rollback := fun bad p _ => congrFun (hs.rollback bad) p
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


  have fields (p n d : Nat) (ok : d+8 ≤ n) (fit : Fits p n)
      (region : ∀ q, Within p n q → contract.readable m₁ a q) :
      u64At m₁ (p+d) = u64At m₂ (p+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (p+d+j) = addr (p+d) + addr j from BitVec.ofNat_add ..]
    rw [← BitVec.ofNat_add,Nat.add_assoc,BitVec.ofNat_add]
    exact region _ (within_of_add fit (by omega : d+j < n))
  have key : u64At m₁ a.query = u64At m₂ a.query :=
    fields a.query _ 0 (by decide) he.queryFit (fun _ h => Or.inr (Or.inl h))
  have agree (i : Nat) (lt : i < a.count) : hit m₁ a i ↔ hit m₂ a i := by
    have row := fields a.table _ (i*24) (by have := fitAt he (Nat.le_of_lt lt);omega)
      he.tableFit (fun _ h => Or.inl h)
    unfold hit atIndex
    rw [row,key]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,endLog,exitData,absentData,absentPath,balanceAt,valid,wantedEq,key,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [path,items,endLog,exitData,absentData,absentPath,balanceAt,valid,wantedEq,key,hp.1,hp.2.2.2.2.2.1,eq,same.1,same.2,and_self]
  have all := aux a.count 0 (by omega)
  exact ⟨by simp only [trace,hp.1,all.1],all.2⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeRewardEntry.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x24000, 0x25000, 0x30000, 0, 0⟩
  let mem : Mem := (mkCodeMem base imageBytes).writeSize .q (addr 0x24000) 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.balances)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 12336 p ∨ Within 0x24000 24 p ∨ Within 0x25000 0 p); unfold Within; omega
      · change ¬(Within 0x20038 12336 p ∨ Within 0x30000 16 p); unfold Within; omega
    · intro p hp
      change (Within 0x20038 12336 p ∨ Within 0x30000 16 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeRewardEntry
