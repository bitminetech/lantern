import LanternReference.NodeEth1Period
import LanternModels.X86_64.lantern_node_eth1_periodImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeEth1Period

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Period Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_node_eth1_period.bytes0
  | .minimal => lantern_node_eth1_period.bytes1

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 16

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def readSlot : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def readLength : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
private def readFork : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx }), 3⟩
private def shiftEpoch (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
private def alignEpoch (p : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
abbrev mulNodes : Instr := ⟨.muldiv .mul .q (.reg .r8), 3⟩
abbrev joMul : Instr := ⟨.jcc .o 32, 2⟩
abbrev addGenesis : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
abbrev jcSum : Instr := ⟨.jcc .b 27, 2⟩
abbrev failure : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
private def loadMagic : Instr := ⟨.mov .q (.reg .r8) (.imm magic), 10⟩
private def eighth : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩
private def finishDiv : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 4), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rdx), 3⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, readSlot, [0x48, 0x8b, 0x07]),
   (3, readLength, [0x4c, 0x8b, 0x06]),
   (6, readFork, [0x4c, 0x8b, 0x0a]),
   (9, shiftEpoch p, [0x48, 0xc1, 0xe8, UInt8.ofNat (amount p)]),
   (13, alignEpoch p, [0x48, 0xc1, 0xe0, UInt8.ofNat (amount p)]),
   (17, mulNodes, [0x49, 0xf7, 0xe0]),
   (20, joMul, [0x70, 0x20]),
   (22, addGenesis, [0x4c, 0x01, 0xc8]),
   (25, jcSum, [0x72, 0x1b]),
   (27, loadMagic, [0x49, 0xb8, 0xcf, 0xf7, 0x53, 0xe3, 0xa5, 0x9b, 0xc4, 0x20]),
   (37, eighth, [0x48, 0xc1, 0xe8, 0x03]),
   (41, mulNodes, [0x49, 0xf7, 0xe0]),
   (44, finishDiv, [0x48, 0xc1, 0xea, 0x04]),
   (48, storeRoom, [0x48, 0x89, 0x11]),
   (51, zeroStatus, [0x31, 0xc0]),
   (53, returnInstr, [0xc3]),
   (54, failure, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (59, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 60 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → t.regs.get g = s.regs.get g)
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
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    machine.returned e f ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.preset) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.preset) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 60) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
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


private theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 60)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rdx ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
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


private theorem readSlotStep {s : Cpu} (h : s.ms = none) :
    X86.step readSlot s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readSlot,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem readLengthStep {s : Cpu} (h : s.ms = none) :
    X86.step readLength s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readLength,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem readForkStep {s : Cpu} (h : s.ms = none) :
    X86.step readFork s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readFork,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem storeRoomStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeRoom,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }
theorem movImmStep (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step ⟨.mov .d (.reg r) (.imm v), 5⟩ s = next (put s r (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem mulNodesStep (s : Cpu) (h : Live s) :
    step mulNodes s =
      next { put (put s .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get .r8)).1)
                 .rdx (Value.mulPair .q (s.regs.get .rax) (s.regs.get .r8)).2 with
        flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get .r8))
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3 := by
  simp [step, Cpu.stopped, h, Cpu.readOperand, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, getReg_q, Value.writeView]

theorem addGenesisStep (s : Cpu) (h : Live s) :
    step addGenesis s =
      next { put s .rax (s.regs.get .rax + s.regs.get .r9) with
        flags := Flags.add .q (s.regs.get .rax) (s.regs.get .r9) s.flags } 3 := by
  rw [step_add_reg_reg .q .rax .r9 h]
  simp [getReg_q, Value.writeView, Flags.addResult]

private theorem branchStep {s : Cpu} {off d : Nat} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr 54) = true) (hd : off + 2 + d = 54) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), 2⟩ s =
      { s with rip := e.base + addr (if take then 54 else off + 2) } := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr 54 := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest


private theorem mulBits (x y : Val) :
    Value.mulPair .q x y = (x * y, high x y) := by
  apply Prod.ext
  · rw [BitVec.toNat_eq]
    simp [Value.mulPair, uval_q, Size.bits, BitVec.toNat_ofNat, BitVec.toNat_mul]
  · simp [Value.mulPair, high, uval_q, Size.bits]

private theorem overflowBits (x y : Val) :
    Value.mulOverflow .q x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  change ((addr ((Value.uval .q x * Value.uval .q y) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q]
  have hh := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  have bound : x.toNat * y.toNat < 2^128 := hh
  have hz : addr (x.toNat * y.toNat / 2^64) = 0 ↔ x.toNat * y.toNat < 2^64 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change _ = 0 ↔ _
    omega
  by_cases h : 2^64 ≤ x.toNat * y.toNat
  · have hne := mt hz.mp (Nat.not_lt.mpr h)
    rw [decide_eq_true h, bne_iff_ne]
    exact hne
  · rw [hz.mpr (Nat.lt_of_not_ge h),decide_eq_false h]
    rfl

private theorem shiftEpochStep {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (shiftEpoch p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax >>> amount p := by
  intro b
  unfold b shiftEpoch
  rw [step_shift_reg_nonzero .shr .q .rax _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [amount,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 11#8 = 11 from rfl]

private theorem alignEpochStep {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (alignEpoch p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax <<< amount p := by
  intro b
  unfold b alignEpoch
  rw [step_shift_reg_nonzero .shl .q .rax _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [amount,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 11#8 = 11 from rfl]

private theorem eighthStep {s : Cpu} (h : s.ms = none) :
    let b := step (eighth) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax >>> (3 : Nat) := by
  intro b
  unfold b eighth
  rw [step_shift_reg_nonzero .shr .q .rax _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 3#8 = 3 from rfl,show Flags.shiftCount .q 11#8 = 11 from rfl]

private theorem finishDivStep {s : Cpu} (h : s.ms = none) :
    let b := step (finishDiv) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rdx = s.regs.get .rdx >>> (4 : Nat) := by
  intro b
  unfold b finishDiv
  rw [step_shift_reg_nonzero .shr .q .rdx _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 4#8 = 4 from rfl,show Flags.shiftCount .q 11#8 = 11 from rfl]

private theorem magicStep (s : Cpu) (h : Live s) :
    step loadMagic s = next (put s .r8 magic) 10 := by
  unfold loadMagic
  rw [step_mov_reg_imm .q .r8 magic h]
  simp [Value.writeView]

private theorem failed {m : Memory} {a : Args} {e : Env} {s : Cpu} (he : Entry m a)
    (ha : admitted e m a) (h : At e s 54 e.cpu.mem) (bad : 2^64 ≤ total m a) :
    Runs e m a s [(e.base+addr 54,failure),(e.base+addr 59,returnInstr)]
      [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨t,ht⟩ : ∃ t, t = step failure s := ⟨_,rfl⟩
  have hnext : t = next (put s .rax 4) 5 := ht.trans (movImmStep s .rax 4 h.live)
  have H : At e t 59 e.cpu.mem := by
    rw [hnext]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have ret := done he ha 59 rfl (by decide) t H (ha.1.loaded ▸ ha.2.loaded) (by
    rw [show t.regs.get .rax = 4 by rw [hnext]; rfl,funext ha.2.memory]
    exact rollback bad)
  exact prepend ha h (loaded ha h) rfl (by decide) ht rfl rfl rfl (items := []) rfl ret

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  let p := a.preset
  [(e.base+addr 0,readSlot), (e.base+addr 3,readLength), (e.base+addr 6,readFork), (e.base+addr 9,shiftEpoch p), (e.base+addr 13,alignEpoch p), (e.base+addr 17,mulNodes), (e.base+addr 20,joMul)] ++
  (if 2^64 ≤ product m a then [(e.base+addr 54,failure), (e.base+addr 59,returnInstr)] else
    [(e.base+addr 22,addGenesis), (e.base+addr 25,jcSum)] ++
    (if 2^64 ≤ total m a then [(e.base+addr 54,failure), (e.base+addr 59,returnInstr)] else
      [(e.base+addr 27,loadMagic), (e.base+addr 37,eighth), (e.base+addr 41,mulNodes), (e.base+addr 44,finishDiv), (e.base+addr 48,storeRoom), (e.base+addr 51,zeroStatus), (e.base+addr 53,returnInstr)]))

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.slot + 0), 8⟩, ⟨false, addr (a.duration + 0), 8⟩, ⟨false, addr (a.genesis + 0), 8⟩] ++
    (if total m a < 2^64 then [⟨true, addr a.out, 8⟩] else []) ++
   [⟨false, e.cpu.regs.get .rsp, 8⟩]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have slotArg : e.cpu.regs.get .rdi = addr a.slot := ha.2.argValues 0 (by simp [argsList])
  have durationArg : e.cpu.regs.get .rsi = addr a.duration := ha.2.argValues 1 (by simp [argsList])
  have genesisArg : e.cpu.regs.get .rdx = addr a.genesis := ha.2.argValues 2 (by simp [argsList])
  have outArg : e.cpu.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  obtain ⟨b,hb⟩ : ∃ b, b = step readSlot e.cpu := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step readLength b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step readFork c := ⟨_,rfl⟩
  have B : At e b 3 e.cpu.mem := by
    rw [hb,readSlotStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 6 e.cpu.mem := by
    rw [hc,readLengthStep B.live]
    refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have D : At e d 9 e.cpu.mem := by
    rw [hd,readForkStep C.live]
    refine C.same (len := 3) C.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have lengthPtr : b.regs.get .rsi = addr a.duration := by rw [hb,readSlotStep h.live];exact durationArg
  have forkPtr : c.regs.get .rdx = addr a.genesis := by
    rw [hc,readLengthStep B.live,hb,readSlotStep h.live];exact genesisArg
  have value : d.regs.get .rax = addr (u64At m a.slot) := by
    rw [hd,readForkStep C.live,hc,readLengthStep B.live]
    change b.regs.get .rax = _
    rw [hb,readSlotStep h.live,Cpu.setRip_regs,setReg_q_same,slotArg]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.slotFits
  have len : d.regs.get .r8 = addr (u64At m a.duration) := by
    rw [hd,readForkStep C.live]
    change c.regs.get .r8 = _
    rw [hc,readLengthStep B.live,Cpu.setRip_regs,setReg_q_same,lengthPtr,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.durationFits
  have origin : d.regs.get .r9 = addr (u64At m a.genesis) := by
    rw [hd,readForkStep C.live,Cpu.setRip_regs,setReg_q_same,forkPtr,C.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.genesisFits
  have o0 : accessOf readSlot e.cpu = [⟨false,addr a.slot,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readSlot,Ea.addr,Ea.offset,slotArg]
  have o3 : accessOf readLength b = [⟨false,addr a.duration,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readLength,Ea.addr,Ea.offset,lengthPtr]
  have o6 : accessOf readFork c = [⟨false,addr a.genesis,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readFork,Ea.addr,Ea.offset,forkPtr]
  obtain ⟨f,hf⟩ : ∃ f, f = step (shiftEpoch a.preset) d := ⟨_,rfl⟩
  obtain ⟨live3,memPc3,mem3,reg3,df3,fp3,res3⟩ := shiftEpochStep a.preset D.live
  have F : At e f 13 e.cpu.mem := by
    rw [hf]
    exact D.same (len := 4) live3 memPc3 mem3
      (fun u hr _ hd _ => reg3 u hr) df3 fp3
  obtain ⟨g,hg⟩ : ∃ g, g = step (alignEpoch a.preset) f := ⟨_,rfl⟩
  obtain ⟨live4,memPc4,mem4,reg4,df4,fp4,res4⟩ := alignEpochStep a.preset F.live
  have G : At e g 17 e.cpu.mem := by
    rw [hg]
    exact F.same (len := 4) live4 memPc4 mem4
      (fun u hr _ hd _ => reg4 u hr) df4 fp4
  obtain ⟨j,hj⟩ : ∃ j, j = step (mulNodes) g := ⟨_,rfl⟩
  have J : At e j 20 e.cpu.mem := by
    rw [hj,mulNodesStep g G.live]
    refine G.same (len := 3) G.live rfl rfl ?_ rfl rfl
    intro u hr hv hd hw
    cases u <;> first | rfl | exact (hr rfl).elim | exact (hd rfl).elim | exact (hw rfl).elim
  have alignedWord : g.regs.get .rax = aligned m a := by
    rw [hg,res4,hf,res3,value]
    rfl
  have durationWord : g.regs.get .r8 = addr (u64At m a.duration) := by
    rw [hg,reg4 _ (by decide),hf,reg3 _ (by decide),len]
  have originWord : j.regs.get .r9 = addr (u64At m a.genesis) := by
    rw [hj,mulNodesStep _ G.live]
    change g.regs.get .r9 = _
    rw [hg,reg4 _ (by decide),hf,reg3 _ (by decide),origin]
  have lowWord : j.regs.get .rax = low m a := by
    rw [hj,mulNodesStep _ G.live,alignedWord,durationWord,mulBits]
    rfl
  have flag1 : Cc.o.eval j.flags = decide (2^64 ≤ product m a) := by
    rw [hj,mulNodesStep _ G.live,alignedWord,durationWord,overflowBits,aligned_nat,word]
    rfl
  have destOK := bytesLoaded_canonical_at hcode 54 (by rw [bodySize]; decide)
  obtain ⟨k,hk⟩ : ∃ k, k = step (joMul) j := ⟨_,rfl⟩
  by_cases hp : 2^64 ≤ product m a
  · have next54 : k = { j with rip := e.base + addr 54 } := by
      rw [hk]
      exact branchStep (off := 20) (d := 32) .o e J.pc J.live destOK rfl true
        (flag1.trans (by simp [hp]))
    have K : At e k 54 e.cpu.mem := by
      rw [next54]
      exact ⟨J.live,rfl,J.memory,J.regs,J.direction,J.fp⟩
    have hover : 2^64 ≤ total m a := by unfold total; omega
    have last := failed he ha K hover
    rw [trace,ite_eq_left hp,accesses,ite_eq_right (Nat.not_lt.mpr hover)]
    have rest20 := prepend ha J (loaded ha J) rfl (by change 20 + 2 ≤ 60; decide) hk rfl rfl rfl (items := []) rfl last
    have rest17 := prepend ha G (loaded ha G) rfl (by change 17 + 3 ≤ 60; decide) hj rfl rfl rfl (items := []) rfl rest20
    have rest13 := prepend ha F (loaded ha F) rfl (by change 13 + 4 ≤ 60; decide) hg rfl rfl rfl (items := []) rfl rest17
    have rest9 := prepend ha D (loaded ha D) rfl (by change 9 + 4 ≤ 60; decide) hf rfl rfl rfl (items := []) rfl rest13
    have rest6 := prepend ha C (loaded ha C) rfl (by change 6 + 3 ≤ 60; decide) hd rfl rfl rfl o6 rest9
    have rest3 := prepend ha B (loaded ha B) rfl (by change 3 + 3 ≤ 60; decide) hc rfl rfl rfl o3 rest6
    have rest0 := prepend ha h (loaded ha h) rfl (by change 0 + 3 ≤ 60; decide) hb rfl rfl rfl o0 rest3
    exact rest0
  have next22 : k = { j with rip := e.base + addr 22 } := by
    rw [hk]
    exact branchStep (off := 20) (d := 32) .o e J.pc J.live destOK rfl false
      (flag1.trans (by simp [hp]))
  have K : At e k 22 e.cpu.mem := by
    rw [next22]
    exact ⟨J.live,rfl,J.memory,J.regs,J.direction,J.fp⟩
  obtain ⟨l,hl⟩ : ∃ l, l = step (addGenesis) k := ⟨_,rfl⟩
  have L : At e l 25 e.cpu.mem := by
    rw [hl,addGenesisStep k K.live]
    refine K.same (len := 3) K.live rfl rfl ?_ rfl rfl
    intro u hr hv hd hw
    cases u <;> first | rfl | exact (hr rfl).elim | exact (hd rfl).elim | exact (hw rfl).elim
  have plus : l.regs.get .rax = sum m a := by
    rw [hl,addGenesisStep k K.live,next22]
    change j.regs.get .rax + j.regs.get .r9 = _
    rw [lowWord,originWord]
    rfl
  have flag2 : Cc.b.eval l.flags = decide (2^64 ≤ total m a) := by
    rw [hl,addGenesisStep k K.live,next22]
    change (Flags.add .q (j.regs.get .rax) (j.regs.get .r9) j.flags).cf = _
    rw [lowWord,originWord]
    simp only [Flags.add,Flags.addCF,Size.bits,uval_q,low_nat,word,
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge hp),total]
    rfl
  obtain ⟨n,hn⟩ : ∃ n, n = step (jcSum) l := ⟨_,rfl⟩
  by_cases htotal : 2^64 ≤ total m a
  · have next54 : n = { l with rip := e.base + addr 54 } := by
      rw [hn]
      exact branchStep (off := 25) (d := 27) .b e L.pc L.live destOK rfl true
        (flag2.trans (by simp [htotal]))
    have N : At e n 54 e.cpu.mem := by
      rw [next54]
      exact ⟨L.live,rfl,L.memory,L.regs,L.direction,L.fp⟩
    have last := failed he ha N htotal
    rw [trace,ite_eq_right hp,ite_eq_left htotal,accesses,ite_eq_right (Nat.not_lt.mpr htotal)]
    have rest25 := prepend ha L (loaded ha L) rfl (by change 25 + 2 ≤ 60; decide) hn rfl rfl rfl (items := []) rfl last
    have rest22 := prepend ha K (loaded ha K) rfl (by change 22 + 3 ≤ 60; decide) hl rfl rfl rfl (items := []) rfl rest25
    have rest20 := prepend ha J (loaded ha J) rfl (by change 20 + 2 ≤ 60; decide) hk rfl rfl rfl (items := []) rfl rest22
    have rest17 := prepend ha G (loaded ha G) rfl (by change 17 + 3 ≤ 60; decide) hj rfl rfl rfl (items := []) rfl rest20
    have rest13 := prepend ha F (loaded ha F) rfl (by change 13 + 4 ≤ 60; decide) hg rfl rfl rfl (items := []) rfl rest17
    have rest9 := prepend ha D (loaded ha D) rfl (by change 9 + 4 ≤ 60; decide) hf rfl rfl rfl (items := []) rfl rest13
    have rest6 := prepend ha C (loaded ha C) rfl (by change 6 + 3 ≤ 60; decide) hd rfl rfl rfl o6 rest9
    have rest3 := prepend ha B (loaded ha B) rfl (by change 3 + 3 ≤ 60; decide) hc rfl rfl rfl o3 rest6
    have rest0 := prepend ha h (loaded ha h) rfl (by change 0 + 3 ≤ 60; decide) hb rfl rfl rfl o0 rest3
    exact rest0
  have next27 : n = { l with rip := e.base + addr 27 } := by
    rw [hn]
    exact branchStep (off := 25) (d := 27) .b e L.pc L.live destOK rfl false
      (flag2.trans (by simp [htotal]))
  have N : At e n 27 e.cpu.mem := by
    rw [next27]
    exact ⟨L.live,rfl,L.memory,L.regs,L.direction,L.fp⟩
  obtain ⟨p,hp0⟩ : ∃ p, p = step (loadMagic) n := ⟨_,rfl⟩
  have P : At e p 37 e.cpu.mem := by
    rw [hp0,magicStep n N.live]
    refine N.same (len := 10) N.live rfl rfl ?_ rfl rfl
    intro u hr hv hd hw
    cases u <;> first | rfl | exact (hr rfl).elim | exact (hd rfl).elim | exact (hw rfl).elim
  obtain ⟨r,hr⟩ : ∃ r, r = step (eighth) p := ⟨_,rfl⟩
  obtain ⟨live10,memPc10,mem10,reg10,df10,fp10,res10⟩ := eighthStep P.live
  have R : At e r 41 e.cpu.mem := by
    rw [hr]
    exact P.same (len := 4) live10 memPc10 mem10
      (fun u hr _ hd _ => reg10 u hr) df10 fp10
  obtain ⟨v,hv⟩ : ∃ v, v = step (mulNodes) r := ⟨_,rfl⟩
  have V : At e v 44 e.cpu.mem := by
    rw [hv,mulNodesStep r R.live]
    refine R.same (len := 3) R.live rfl rfl ?_ rfl rfl
    intro u hr hv hd hw
    cases u <;> first | rfl | exact (hr rfl).elim | exact (hd rfl).elim | exact (hw rfl).elim
  obtain ⟨t,ht⟩ : ∃ t, t = step (finishDiv) v := ⟨_,rfl⟩
  obtain ⟨live12,memPc12,mem12,reg12,df12,fp12,res12⟩ := finishDivStep V.live
  have T : At e t 48 e.cpu.mem := by
    rw [ht]
    exact V.same (len := 4) live12 memPc12 mem12
      (fun u hr _ hd _ => reg12 u hd) df12 fp12
  obtain ⟨z,hz⟩ : ∃ z, z = step (storeRoom) t := ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, y = step (zeroStatus) z := ⟨_,rfl⟩
  have dest : t.regs.get .rcx = addr a.out :=
    (T.regs .rcx (by decide) (by decide) (by decide) (by decide)).trans outArg
  have eighthVal : r.regs.get .rax = sum m a >>> (3 : Nat) := by
    rw [hr,res10,hp0,magicStep _ N.live,next27]
    exact congrArg (fun w : Val => w >>> (3 : Nat)) plus
  have mulVal : r.regs.get .r8 = magic := by
    rw [hr,reg10 _ (by decide),hp0,magicStep _ N.live]
    rfl
  have resultVal : t.regs.get .rdx = pick m a := by
    rw [ht,res12,hv,mulNodesStep _ R.live,eighthVal,mulVal,mulBits]
    rfl
  let val := (pick m a).toNat
  obtain ⟨bytes,w⟩ := write ha hcode a.out val he.outFits (pick m a).isLt (fun _ hq => hq)
  let written := e.cpu.mem.writeSize .q (addr a.out) (addr val)
  have Z : At e z 51 written := by
    rw [hz,storeRoomStep T.live]
    refine ⟨T.live,?_,?_,T.regs,T.direction,T.fp⟩
    · change t.rip + addr 3 = _
      rw [T.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change t.mem.writeSize .q _ _ = _
      rw [T.memory,dest,resultVal]
      simp [written,val,addr]
  have w' : Write m a.out val written.read := by rw [← funext ha.2.memory];exact w
  obtain ⟨Y,zero⟩ := zeroed Z hy
  have last := done he ha 53 rfl (by decide) y Y bytes (by rw [zero];exact post (Nat.lt_of_not_ge htotal) w')
  have o48 : accessOf storeRoom t = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,storeRoom,Ea.addr,Ea.offset,dest]
  rw [trace,ite_eq_right hp,ite_eq_right htotal,accesses,ite_eq_left (Nat.lt_of_not_ge htotal)]
  have rest51 := prepend ha Z (by rw [Z.memory]; exact bytes) rfl (by change 51 + 2 ≤ 60; decide) hy rfl rfl rfl (items := []) rfl last
  have rest48 := prepend ha T (loaded ha T) rfl (by change 48 + 3 ≤ 60; decide) hz rfl rfl rfl o48 rest51
  have rest44 := prepend ha V (loaded ha V) rfl (by change 44 + 4 ≤ 60; decide) ht rfl rfl rfl (items := []) rfl rest48
  have rest41 := prepend ha R (loaded ha R) rfl (by change 41 + 3 ≤ 60; decide) hv rfl rfl rfl (items := []) rfl rest44
  have rest37 := prepend ha P (loaded ha P) rfl (by change 37 + 4 ≤ 60; decide) hr rfl rfl rfl (items := []) rfl rest41
  have rest27 := prepend ha N (loaded ha N) rfl (by change 27 + 10 ≤ 60; decide) hp0 rfl rfl rfl (items := []) rfl rest37
  have rest25 := prepend ha L (loaded ha L) rfl (by change 25 + 2 ≤ 60; decide) hn rfl rfl rfl (items := []) rfl rest27
  have rest22 := prepend ha K (loaded ha K) rfl (by change 22 + 3 ≤ 60; decide) hl rfl rfl rfl (items := []) rfl rest25
  have rest20 := prepend ha J (loaded ha J) rfl (by change 20 + 2 ≤ 60; decide) hk rfl rfl rfl (items := []) rfl rest22
  have rest17 := prepend ha G (loaded ha G) rfl (by change 17 + 3 ≤ 60; decide) hj rfl rfl rfl (items := []) rfl rest20
  have rest13 := prepend ha F (loaded ha F) rfl (by change 13 + 4 ≤ 60; decide) hg rfl rfl rfl (items := []) rfl rest17
  have rest9 := prepend ha D (loaded ha D) rfl (by change 9 + 4 ≤ 60; decide) hf rfl rfl rfl (items := []) rfl rest13
  have rest6 := prepend ha C (loaded ha C) rfl (by change 6 + 3 ≤ 60; decide) hd rfl rfl rfl o6 rest9
  have rest3 := prepend ha B (loaded ha B) rfl (by change 3 + 3 ≤ 60; decide) hc rfl rfl rfl o3 rest6
  have rest0 := prepend ha h (loaded ha h) rfl (by change 0 + 3 ≤ 60; decide) hb rfl rfl rfl o0 rest3
  exact rest0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  have full : x ∈ [DataAccess.mk false (addr (a.slot + 0)) 8,
      DataAccess.mk false (addr (a.duration + 0)) 8, DataAccess.mk false (addr (a.genesis + 0)) 8,
      DataAccess.mk true (addr a.out) 8, DataAccess.mk false (e.cpu.regs.get .rsp) 8] := by
    by_cases h : total m a < 2^64 <;> simp only [accesses,h,ite_true,ite_false,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hraw ⊢
    · exact hraw
    · rcases hraw with h | h | h | h <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at full
  rcases full with rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (fieldWithin he.slotFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inl (fieldWithin he.durationFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (fieldWithin he.genesisFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))
  · rw [← hwrite]; exact writeAccess he hp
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

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ 16 ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · by_cases hp : 2^64 ≤ product m a <;> by_cases ht : 2^64 ≤ total m a <;> simp [trace,hp,ht]
  · simp only [trace, List.cons_append, List.map_cons, observe, ne_eq, List.cons_ne_nil, not_false_eq_true]

attribute [local irreducible] result total

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ 16) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ m₁ a = accesses e₂ m₂ a := by
    simp only [accesses, (publicFields he₁ hmem).2, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  have hlen : (trace e₁ m₁ a).length = (trace e₂ m₂ a).length := by
    obtain ⟨hp,ht⟩ := publicFields he₁ hmem
    simp only [trace,hp,ht,hpub.1]
  generalize trace e₁ m₁ a = tr₁ at hp₁ heq hc₁ hlen
  generalize trace e₂ m₂ a = tr₂ at hp₂ heq hc₂ hlen
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, hlen⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeEth1Period.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  obtain ⟨hp,ht⟩ := publicFields he₁ hmem
  simp only [trace,hp,ht,hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x20080, 0x200c0, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes .mainnet)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.slot)).set .rsi (addr args.duration)).set .rdx
      (addr args.genesis)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .mainnet).size, fetchAt (imageBytes .mainnet) (instrAt .mainnet) base, bytesLoaded (imageBytes .mainnet) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes .mainnet) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .mainnet).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20080 8 p ∨ Within 0x200c0 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .mainnet).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodeEth1Period
