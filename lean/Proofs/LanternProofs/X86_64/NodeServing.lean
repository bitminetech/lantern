import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.NodeServing
import LanternModels.X86_64.lantern_node_servingImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeServing

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeServing Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_serving.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := (16+6*a.stride)*a.count+10



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i2 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def i5 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
private def i8 : Instr := ⟨.jcc .e 66, 2⟩
private def i10 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i13 : Instr := ⟨.jcc .ae 61, 2⟩
private def i15 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 32 }), 4⟩
private def i19 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm (3)), 4⟩
private def i23 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm (2)), 4⟩
private def i27 : Instr := ⟨.jcc .ae 30, 2⟩
private def i29 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 40 }), 4⟩
private def i33 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 80 }), 4⟩
private def i37 : Instr := ⟨.shift .shr .q (.reg .r10) (.imm8 3), 4⟩
private def i41 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩
private def i44 : Instr := ⟨.jcc .ae 13, 2⟩
private def i46 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rdi, index := some .r9, scale := .s8, disp := 88 }), 5⟩
private def i51 : Instr := ⟨.jcc .e 16, 2⟩
private def i53 : Instr := ⟨.bin .add .q (.reg .r9) (.imm (1)), 4⟩
private def i57 : Instr := ⟨.jmp (.rel (-18)), 2⟩
private def i59 : Instr := ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rsi, disp := 24 }), 4⟩
private def i63 : Instr := ⟨.bin .add .q (.reg .rax) (.imm (1)), 4⟩
private def i67 : Instr := ⟨.jmp (.rel (-59)), 2⟩
private def i69 : Instr := ⟨.mov .d (.reg .rax) (.imm (1)), 5⟩
private def i74 : Instr := ⟨.jmp (.rel (2)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, i2, [0x4c, 0x8b, 0x02]),
   (5, i5, [0x4d, 0x85, 0xc0]),
   (8, i8, [0x74, 0x42]),
   (10, i10, [0x48, 0x3b, 0x06]),
   (13, i13, [0x73, 0x3d]),
   (15, i15, [0x4c, 0x8b, 0x4f, 0x20]),
   (19, i19, [0x49, 0x83, 0xe9, 0x03]),
   (23, i23, [0x49, 0x83, 0xf9, 0x02]),
   (27, i27, [0x73, 0x1e]),
   (29, i29, [0x4c, 0x8b, 0x4f, 0x28]),
   (33, i33, [0x4c, 0x8b, 0x57, 0x50]),
   (37, i37, [0x49, 0xc1, 0xea, 0x03]),
   (41, i41, [0x4d, 0x39, 0xd1]),
   (44, i44, [0x73, 0x0d]),
   (46, i46, [0x4e, 0x3b, 0x44, 0xcf, 0x58]),
   (51, i51, [0x74, 0x10]),
   (53, i53, [0x49, 0x83, 0xc1, 0x01]),
   (57, i57, [0xeb, 0xee]),
   (59, i59, [0x48, 0x03, 0x7e, 0x18]),
   (63, i63, [0x48, 0x83, 0xc0, 0x01]),
   (67, i67, [0xeb, 0xc5]),
   (69, i69, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (74, i74, [0xeb, 0x02]),
   (76, zeroStatus, [0x31, 0xc0]),
   (78, publish, [0x48, 0x89, 0x01]),
   (81, zeroStatus, [0x31, 0xc0]),
   (83, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 84 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h9 h10 h11 => (regs g hg hc hd he8 h9 h10 h11).trans (h.regs g hg hc hd he8 h9 h10 h11),
    direction.trans h.direction, fp.trans h.fp⟩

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

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    f.ms = none ∧ machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded imageBytes e.base (output e a v) := by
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
    (fits : i + op.len ≤ 84) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,live,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,live,abi,frame,?_,?_,?_⟩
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 84)
    (s : Cpu) (p : At e s i (output e a v)) (zero : s.regs.get .rax = 0) :
    Runs e a s v [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨lf,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,lf,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem zeroStatusStep {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i2Step {s : Cpu} (h : s.ms = none) :
    X86.step i2 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdx + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i15Step {s : Cpu} (h : s.ms = none) :
    X86.step i15 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rdi + addr 32)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i19Step {s : Cpu} (h : s.ms = none) :
    X86.step i19 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r9) (3#64) s.flags)).setReg .q .r9 (s.regs.get .r9 - 3#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rdi + addr 40)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rdi + addr 80)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i53Step {s : Cpu} (h : s.ms = none) :
    X86.step i53 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (1#64) s.flags)).setReg .q .r9 (s.regs.get .r9 + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i59Step {s : Cpu} (h : s.ms = none) :
    X86.step i59 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) ((s.mem.readSize .q (s.regs.get .rsi + addr 24))) s.flags)).setReg .q .rdi (s.regs.get .rdi + (s.mem.readSize .q (s.regs.get .rsi + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i63Step {s : Cpu} (h : s.ms = none) :
    X86.step i63 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax (s.regs.get .rax + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i69Step {s : Cpu} (h : s.ms = none) :
    X86.step i69 s =
      (s.setReg .d .rax (1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl


open Lantern.Proofs.X86_64.lantern_trie_hp
  (byCount byCountR dynamicRStep dynamicStep readCount readCountR shifted shrStep)

private theorem testStep {s : Cpu} (h : s.ms = none) :
    X86.step i5 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i10Step {s : Cpu} (h : s.ms = none) :
    X86.step i10 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 0)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (2#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i41Step {s : Cpu} (h : s.ms = none) :
    X86.step i41 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i41,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r9 * 8 + addr 88)) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem zeroStatusWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,zeroStatusStep h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i2Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i2 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdx + addr 0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i2Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i5Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i5 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r8 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,testStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i10Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i10 s) :
    At e b (i+3) mem ∧ Cc.eval .ae b.flags = decide ((s.mem.readSize .q (s.regs.get .rsi + addr 0)).toNat ≤ (s.regs.get .rax).toNat) ∧ b.regs = s.regs := by
  rw [hb,i10Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i15Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rdi + addr 32))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i15Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i19Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i19 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 - 3#64) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i19Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+4) mem ∧ Cc.eval .ae b.flags = decide ((2#64).toNat ≤ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rdi + addr 40))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rdi + addr 80))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i37Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 >>> (3 : Nat)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  have eq : step i37 s = shifted s .shr .r10 3 (s.regs.get .r10 >>> (3 : Nat)) 4 :=
    shrStep s .r10 3 3 4 h.live (by decide) (by decide)
  rw [hb,eq]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i41Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+3) mem ∧ Cc.eval .ae b.flags = decide ((s.regs.get .r10).toNat ≤ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i41Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i46Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+5) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r8 = s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r9 * 8 + addr 88)) ∧ b.regs = s.regs := by
  rw [hb,i46Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact cc_eq _ _ _

private theorem i53Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i53 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + 1#64) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i53Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i59Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + (s.mem.readSize .q (s.regs.get .rsi + addr 24))) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i59Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i63Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i69Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i69Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (outArg : s.regs.get .rcx = addr a.out) (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,outArg]

private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+78,publish),(e.base+81,zeroStatus),(e.base+83,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 78 e.cpu.mem)
    (out : b.regs.get .rcx = addr a.out) (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 78 v b c B hc out val
  obtain ⟨D,z,_⟩ := zeroStatusWrite C hd
  have last := done he ha v 83 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem jump57 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 57 e.cpu.mem) (ht : t = step i57 s) :
    At e t 41 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-18) = e.base + addr 41 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-18)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨41,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i57,step_jmp_rel (-18) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump67 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 67 e.cpu.mem) (ht : t = step i67 s) :
    At e t 10 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-59) = e.base + addr 10 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-59)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨10,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i67,step_jmp_rel (-59) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump74 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 74 e.cpu.mem) (ht : t = step i74 s) :
    At e t 78 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (2) = e.base + addr 78 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (2)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨78,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i74,step_jmp_rel (2) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump8 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 8 e.cpu.mem) (ht : t = step i8 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 76 else 10) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 10 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 66 = e.base + addr 76 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 66) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨76,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 76 else e.base+addr 10} := by
    rw [ht,i8,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump13 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 13 e.cpu.mem) (ht : t = step i13 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 76 else 15) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 15 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 61 = e.base + addr 76 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 61) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨76,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 76 else e.base+addr 15} := by
    rw [ht,i13,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump27 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 27 e.cpu.mem) (ht : t = step i27 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 59 else 29) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 29 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 30 = e.base + addr 59 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 30) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨59,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 59 else e.base+addr 29} := by
    rw [ht,i27,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump44 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 44 e.cpu.mem) (ht : t = step i44 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 59 else 46) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 46 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 13 = e.base + addr 59 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 13) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨59,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 59 else e.base+addr 46} := by
    rw [ht,i44,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump51 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 51 e.cpu.mem) (ht : t = step i51 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 69 else 53) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 53 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 16 = e.base + addr 69 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 16) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨69,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 69 else e.base+addr 53} := by
    rw [ht,i51,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem keyPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdx = addr a.key :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 2 (by simp [argsList]))

private theorem layoutPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.layout :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 1 (by simp [argsList]))


def pathMore (e : Env) (_a : Args) (tail : Log) := (e.base+addr 59,i59) :: (e.base+addr 63,i63) :: (e.base+addr 67,i67) ::
      tail

def pathInner (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) : Nat → Nat → Log
  | _, 0 => (e.base+addr 41,i41) :: (e.base+addr 44,i44) :: tail
  | j, k+1 =>
    (e.base+addr 41,i41) :: (e.base+addr 44,i44) :: (e.base+addr 46,i46) ::
      (e.base+addr 51,i51) :: (if u64At m (item a i j) = key m a then (e.base+addr 69,i69) :: (e.base+addr 74,i74) :: endLog e else
      (e.base+addr 53,i53) :: (e.base+addr 57,i57) :: pathInner e m a i tail (j+1) k)

def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+addr 10,i10) :: (e.base+addr 13,i13) :: (e.base+addr 76,zeroStatus) :: endLog e
  | i, n+1 =>
    let tail := pathMore e a (path e m a (i+1) n)
    (e.base+addr 10,i10) :: (e.base+addr 13,i13) :: (e.base+addr 15,i15) ::
      (e.base+addr 19,i19) :: (e.base+addr 23,i23) :: (e.base+addr 27,i27) ::
      (if active m a i then
      (e.base+addr 29,i29) :: (e.base+addr 33,i33) :: (e.base+addr 37,i37) ::
      pathInner e m a i tail (first m a i) (limit m a i - first m a i)
      else tail)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,zeroStatus) :: (e.base+addr 2,i2) :: (e.base+addr 5,i5) ::
      (e.base+addr 8,i8) :: (if key m a = 0 then (e.base+addr 76,zeroStatus) :: endLog e else path e m a 0 a.count)


def itemsMore (_e : Env) (a : Args) (tail : List DataAccess) := ⟨false,addr (a.layout+24),8⟩ :: tail

def itemsInner (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : List DataAccess) : Nat → Nat → List DataAccess
  | _, 0 => tail
  | j, k+1 =>
    ⟨false,addr (item a i j),8⟩ :: (if u64At m (item a i j) = key m a then exitData e a else
      itemsInner e m a i tail (j+1) k)

def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (a.layout+0),8⟩ :: exitData e a
  | i, n+1 =>
    let tail := itemsMore e a (items e m a (i+1) n)
    ⟨false,addr (a.layout+0),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ :: (if active m a i then
      ⟨false,addr (atIndex a i+40),8⟩ :: ⟨false,addr (atIndex a i+80),8⟩ :: itemsInner e m a i tail (first m a i) (limit m a i - first m a i)
      else tail)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.key+0),8⟩ :: (if key m a = 0 then exitData e a else items e m a 0 a.count)


private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 10 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    s.regs.get .rcx = addr a.out → s.regs.get .r8 = addr (key m a) →
    Runs e a s (search m a i n) (path e m a i n) (items e m a i n)

private def InnerChain (e : Env) (m : Memory) (a : Args) (i n j k : Nat) : Prop :=
  ∀ s, At e s 41 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    s.regs.get .rcx = addr a.out → s.regs.get .r8 = addr (key m a) →
    s.regs.get .r9 = addr j → s.regs.get .r10 = addr (limit m a i) →
    Runs e a s (inner m a i j k (search m a (i+1) n))
      (pathInner e m a i (pathMore e a (path e m a (i+1) n)) j k)
      (itemsInner e m a i (itemsMore e a (items e m a (i+1) n)) j k)

private theorem hit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s69 : Cpu) (H69 : At e s69 69 e.cpu.mem) (out : s69.regs.get .rcx = addr a.out) :
    Runs e a s69 1 ((e.base+addr 69,i69) :: (e.base+addr 74,i74) :: endLog e) (exitData e a) := by
  obtain ⟨s74,eq69⟩ : ∃ b, b = step i69 s69 := ⟨_,rfl⟩
  obtain ⟨H74,set69,keep69⟩ := i69Write H69 eq69
  have val69 : s74.regs.get .rax = addr 1 := by
    rw [set69]
    <;> rfl
  obtain ⟨sExit,eq74⟩ : ∃ b, b = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨HExit,regs74⟩ := jump74 ha H74 eq74
  have tail := finish he ha sExit HExit
    (by rw [regs74,keep69 .rcx (by decide),out]) 1 (by rw [regs74,val69])
  have run74 := prepend ha H74 (loaded ha H74) (op := i74) rfl (by decide) eq74 rfl rfl rfl (items := []) rfl tail
  have run69 := prepend ha H69 (loaded ha H69) (op := i69) rfl (by decide) eq69 rfl rfl rfl (items := []) rfl run74
  exact run69

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s76 : Cpu) (H76 : At e s76 76 e.cpu.mem) (out : s76.regs.get .rcx = addr a.out) :
    Runs e a s76 0 ((e.base+addr 76,zeroStatus) :: endLog e) (exitData e a) := by
  obtain ⟨s78,eq76⟩ : ∃ b, b = step zeroStatus s76 := ⟨_,rfl⟩
  obtain ⟨H78,set76,keep76⟩ := zeroStatusWrite H76 eq76
  have val76 : s78.regs.get .rax = addr 0 := by
    rw [set76]
    <;> rfl
  have tail := finish he ha s78 H78 (by rw [keep76 .rcx (by decide),out]) 0 val76
  have run76 := prepend ha H76 (loaded ha H76) (op := zeroStatus) rfl (by decide) eq76 rfl rfl rfl (items := []) rfl tail
  exact run76

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n) (s59 : Cpu) (H59 : At e s59 59 e.cpu.mem)
    (ix : s59.regs.get .rax = addr i) (row : s59.regs.get .rdi = addr (atIndex a i))
    (out : s59.regs.get .rcx = addr a.out) (idVal : s59.regs.get .r8 = addr (key m a)) :
    Runs e a s59 (search m a (i+1) n)
      (pathMore e a (path e m a (i+1) n)) (itemsMore e a (items e m a (i+1) n)) := by
  obtain ⟨s63,eq59⟩ : ∃ b, b = step i59 s59 := ⟨_,rfl⟩
  obtain ⟨H63,set59,keep59⟩ := i59Write H59 eq59
  have ptr59 : s59.regs.get .rsi + addr 24 = addr (a.layout+24) := by
    rw [layoutPtr ha H59,← BitVec.ofNat_add]
  have read59 : s59.mem.readSize .q (s59.regs.get .rsi + addr 24) = addr (u64At m (a.layout+24)) := by
    rw [ptr59,H59.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.layout+24) 8 by
      have := he.layoutFit;unfold Fits at this ⊢;omega)
  have obs59 : accessOf i59 s59 = [⟨false,addr (a.layout+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset]
    simpa [addr] using ptr59
  have val59 : s63.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [set59,read59,row]
    rw [he.strideEq,← BitVec.ofNat_add,nextIndex]
    <;> rfl
  obtain ⟨s67,eq63⟩ : ∃ b, b = step i63 s63 := ⟨_,rfl⟩
  obtain ⟨H67,set63,keep63⟩ := i63Write H63 eq63
  have val63 : s67.regs.get .rax = addr (i+1) := by
    rw [set63,keep59 .rax (by decide),ix]
    rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨sNext,eq67⟩ : ∃ b, b = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨HNext,regs67⟩ := jump67 ha H67 eq67
  have tail := next sNext HNext
    (by rw [regs67,val63])
    (by rw [regs67,keep63 .rdi (by decide),val59])
    (by rw [regs67,keep63 .rcx (by decide),keep59 .rcx (by decide),out])
    (by rw [regs67,keep63 .r8 (by decide),keep59 .r8 (by decide),idVal])
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by decide) eq67 rfl rfl rfl (items := []) rfl tail
  have run63 := prepend ha H63 (loaded ha H63) (op := i63) rfl (by decide) eq63 rfl rfl rfl (items := []) rfl run67
  have run59 := prepend ha H59 (loaded ha H59) (op := i59) rfl (by decide) eq59 rfl rfl rfl obs59 run63
  exact run59

private theorem probeLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (act : active m a i) (next : Chain e m a (i+1) n)
    (k j : Nat) (bj : j < 2^64) (rem : limit m a i - j = k) : InnerChain e m a i n j k := by
  induction k generalizing j with
  | zero =>
    intro s41 H41 ix row out idVal cursor stop
    obtain ⟨s44,eq41⟩ : ∃ b, b = step i41 s41 := ⟨_,rfl⟩
    obtain ⟨H44,set41,regs41⟩ := i41Write H41 eq41
    obtain ⟨s46,eq44⟩ : ∃ b, b = step i44 s44 := ⟨_,rfl⟩
    obtain ⟨H46,regs44⟩ := jump44 ha H44 eq44 (limit m a i ≤ j) (by
      rw [set41,stop,cursor,show (addr j).toNat = j from Nat.mod_eq_of_lt bj,
        show (addr (limit m a i)).toNat = limit m a i from Nat.mod_eq_of_lt (limitBound m a i)])
    rw [ite_eq_left (by omega : limit m a i ≤ j)] at H46
    have tail := advance he ha i n next s46 H46
      (by rw [regs44,regs41,ix])
      (by rw [regs44,regs41,row])
      (by rw [regs44,regs41,out])
      (by rw [regs44,regs41,idVal])
    have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by decide) eq44 rfl rfl rfl (items := []) rfl tail
    have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by decide) eq41 rfl rfl rfl (items := []) rfl run44
    exact run41

  | succ k ih =>
    intro s41 H41 ix row out idVal cursor stop
    obtain ⟨s44,eq41⟩ : ∃ b, b = step i41 s41 := ⟨_,rfl⟩
    obtain ⟨H44,set41,regs41⟩ := i41Write H41 eq41
    obtain ⟨s46,eq44⟩ : ∃ b, b = step i44 s44 := ⟨_,rfl⟩
    obtain ⟨H46,regs44⟩ := jump44 ha H44 eq44 (limit m a i ≤ j) (by
      rw [set41,stop,cursor,show (addr j).toNat = j from Nat.mod_eq_of_lt bj,
        show (addr (limit m a i)).toNat = limit m a i from Nat.mod_eq_of_lt (limitBound m a i)])
    have hj : j < limit m a i := by omega
    rw [ite_eq_right (by omega : ¬limit m a i ≤ j)] at H46
    obtain ⟨s51,eq46⟩ : ∃ b, b = step i46 s46 := ⟨_,rfl⟩
    obtain ⟨H51,set46,regs46⟩ := i46Write H46 eq46
    have loc : s46.regs.get .rdi + s46.regs.get .r9 * 8 + addr 88 = addr (item a i j) := by
      rw [regs44,regs41,row,cursor,show (8 : Val) = addr 8 from rfl,
        ← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add]
      rfl
    have obs46 : accessOf i46 s46 = [⟨false,addr (item a i j),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
      exact loc
    have val : s46.mem.readSize .q (addr (item a i j)) = addr (u64At m (item a i j)) := by
      rw [H46.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by
        have := fitItem he lt act hj
        have := he.tableFit
        unfold Fits at *
        rw [indexEq]
        omega)
    obtain ⟨s53,eq51⟩ : ∃ b, b = step i51 s51 := ⟨_,rfl⟩
    obtain ⟨H53,regs51⟩ := jump51 ha H51 eq51 (u64At m (item a i j) = key m a) (by
      rw [set46,loc,val,regs44,regs41,idVal]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq,← BitVec.toNat_inj,key,word,word,eq_comm])
    simp only [innerMore,pathInner,itemsInner]
    by_cases found : u64At m (item a i j) = key m a
    · rw [ite_eq_left found] at H53
      simp only [ite_eq_left found]
      have tail := hit he ha s53 H53 (by rw [regs51,regs46,regs44,regs41,out])
      have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by decide) eq51 rfl rfl rfl (items := []) rfl tail
      have run46 := prepend ha H46 (loaded ha H46) (op := i46) rfl (by decide) eq46 rfl rfl rfl obs46 run51
      have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by decide) eq44 rfl rfl rfl (items := []) rfl run46
      have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by decide) eq41 rfl rfl rfl (items := []) rfl run44
      exact run41

    · rw [ite_eq_right found] at H53
      simp only [ite_eq_right found]
      obtain ⟨s57,eq53⟩ : ∃ b, b = step i53 s53 := ⟨_,rfl⟩
      obtain ⟨H57,set53,keep53⟩ := i53Write H53 eq53
      have val53 : s57.regs.get .r9 = addr (j+1) := by
        rw [set53,regs51,regs46,regs44,regs41,cursor]
        rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add]
        <;> rfl
      obtain ⟨sAgain,eq57⟩ : ∃ b, b = step i57 s57 := ⟨_,rfl⟩
      obtain ⟨HAgain,regs57⟩ := jump57 ha H57 eq57
      have lb := limitBound m a i
      have tail := ih (j+1) (by omega) (by omega) sAgain HAgain
        (by rw [regs57,keep53 .rax (by decide),regs51,regs46,regs44,regs41,ix])
        (by rw [regs57,keep53 .rdi (by decide),regs51,regs46,regs44,regs41,row])
        (by rw [regs57,keep53 .rcx (by decide),regs51,regs46,regs44,regs41,out])
        (by rw [regs57,keep53 .r8 (by decide),regs51,regs46,regs44,regs41,idVal])
        (by rw [regs57,val53])
        (by rw [regs57,keep53 .r10 (by decide),regs51,regs46,regs44,regs41,stop])
      have run57 := prepend ha H57 (loaded ha H57) (op := i57) rfl (by decide) eq57 rfl rfl rfl (items := []) rfl tail
      have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by decide) eq53 rfl rfl rfl (items := []) rfl run57
      have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by decide) eq51 rfl rfl rfl (items := []) rfl run53
      have run46 := prepend ha H46 (loaded ha H46) (op := i46) rfl (by decide) eq46 rfl rfl rfl obs46 run51
      have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by decide) eq44 rfl rfl rfl (items := []) rfl run46
      have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by decide) eq41 rfl rfl rfl (items := []) rfl run44
      exact run41

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s10 H10 ix row out idVal
    obtain ⟨s13,eq10⟩ : ∃ b, b = step i10 s10 := ⟨_,rfl⟩
    obtain ⟨H13,set10,regs10⟩ := i10Write H10 eq10
    have ptr10 : s10.regs.get .rsi + addr 0 = addr (a.layout+0) := by
      rw [layoutPtr ha H10,← BitVec.ofNat_add]
    have read10 : s10.mem.readSize .q (s10.regs.get .rsi + addr 0) = addr (u64At m (a.layout+0)) := by
      rw [ptr10,H10.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.layout+0) 8 by
        have := he.layoutFit;unfold Fits at this ⊢;omega)
    have obs10 : accessOf i10 s10 = [⟨false,addr (a.layout+0),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
      simpa [addr] using ptr10
    obtain ⟨s15,eq13⟩ : ∃ b, b = step i13 s13 := ⟨_,rfl⟩
    obtain ⟨H15,regs13⟩ := jump13 ha H13 eq13 (a.count ≤ i) (by
      have b := countBound he
      rw [set10,read10,word,Nat.add_zero,he.countEq,ix,show (addr i).toNat = i from Nat.mod_eq_of_lt (by omega)])
    rw [ite_eq_left (by omega : a.count ≤ i)] at H15
    have tail := miss he ha s15 H15 (by rw [regs13,regs10,out])
    have run13 := prepend ha H13 (loaded ha H13) (op := i13) rfl (by decide) eq13 rfl rfl rfl (items := []) rfl tail
    have run10 := prepend ha H10 (loaded ha H10) (op := i10) rfl (by decide) eq10 rfl rfl rfl obs10 run13
    exact run10

  | succ n ih =>
    intro s10 H10 ix row out idVal
    obtain ⟨s13,eq10⟩ : ∃ b, b = step i10 s10 := ⟨_,rfl⟩
    obtain ⟨H13,set10,regs10⟩ := i10Write H10 eq10
    have ptr10 : s10.regs.get .rsi + addr 0 = addr (a.layout+0) := by
      rw [layoutPtr ha H10,← BitVec.ofNat_add]
    have read10 : s10.mem.readSize .q (s10.regs.get .rsi + addr 0) = addr (u64At m (a.layout+0)) := by
      rw [ptr10,H10.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.layout+0) 8 by
        have := he.layoutFit;unfold Fits at this ⊢;omega)
    have obs10 : accessOf i10 s10 = [⟨false,addr (a.layout+0),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
      simpa [addr] using ptr10
    obtain ⟨s15,eq13⟩ : ∃ b, b = step i13 s13 := ⟨_,rfl⟩
    obtain ⟨H15,regs13⟩ := jump13 ha H13 eq13 (a.count ≤ i) (by
      have b := countBound he
      rw [set10,read10,word,Nat.add_zero,he.countEq,ix,show (addr i).toNat = i from Nat.mod_eq_of_lt (by omega)])
    have lt : i < a.count := by omega
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at H15
    have next := ih (i+1) (by omega)
    obtain ⟨s19,eq15⟩ : ∃ b, b = step i15 s15 := ⟨_,rfl⟩
    obtain ⟨H19,set15,keep15⟩ := i15Write H15 eq15
    have ptr15 : s15.regs.get .rdi + addr 32 = addr (atIndex a i+32) := by
      rw [regs13,regs10,row,← BitVec.ofNat_add]
    have read15 : s15.mem.readSize .q (s15.regs.get .rdi + addr 32) = addr (u64At m (atIndex a i+32)) := by
      rw [ptr15,H15.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+32) 8 by
        have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt he lt;omega)
    have obs15 : accessOf i15 s15 = [⟨false,addr (atIndex a i+32),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i15,Ea.addr,Ea.offset]
      simpa [addr] using ptr15
    have val15 : s19.regs.get .r9 = addr (state m a i) := by
      rw [set15,read15]
      <;> rfl
    obtain ⟨s23,eq19⟩ : ∃ b, b = step i19 s19 := ⟨_,rfl⟩
    obtain ⟨H23,set19,keep19⟩ := i19Write H19 eq19
    have val19 : s23.regs.get .r9 = addr (state m a i) - 3#64 := by
      rw [set19,val15]
      <;> rfl
    obtain ⟨s27,eq23⟩ : ∃ b, b = step i23 s23 := ⟨_,rfl⟩
    obtain ⟨H27,set23,regs23⟩ := i23Write H23 eq23
    obtain ⟨s29,eq27⟩ : ∃ b, b = step i27 s27 := ⟨_,rfl⟩
    obtain ⟨H29,regs27⟩ := jump27 ha H27 eq27 (¬ active m a i) (by
      rw [set23,val19]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq,← activeCmp,Nat.not_lt];rfl)
    simp only [more,path,items]
    by_cases act : active m a i
    · rw [ite_eq_right (fun h => h act)] at H29
      simp only [ite_eq_left act]
      obtain ⟨s33,eq29⟩ : ∃ b, b = step i29 s29 := ⟨_,rfl⟩
      obtain ⟨H33,set29,keep29⟩ := i29Write H29 eq29
      have ptr29 : s29.regs.get .rdi + addr 40 = addr (atIndex a i+40) := by
        rw [regs27,regs23,keep19 .rdi (by decide),keep15 .rdi (by decide),regs13,regs10,row,← BitVec.ofNat_add]
      have read29 : s29.mem.readSize .q (s29.regs.get .rdi + addr 40) = addr (u64At m (atIndex a i+40)) := by
        rw [ptr29,H29.memory]
        exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+40) 8 by
          have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt he lt;omega)
      have obs29 : accessOf i29 s29 = [⟨false,addr (atIndex a i+40),8⟩] := by
        simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset]
        simpa [addr] using ptr29
      have val29 : s33.regs.get .r9 = addr (first m a i) := by
        rw [set29,read29]
        <;> rfl
      obtain ⟨s37,eq33⟩ : ∃ b, b = step i33 s33 := ⟨_,rfl⟩
      obtain ⟨H37,set33,keep33⟩ := i33Write H33 eq33
      have ptr33 : s33.regs.get .rdi + addr 80 = addr (atIndex a i+80) := by
        rw [keep29 .rdi (by decide),regs27,regs23,keep19 .rdi (by decide),keep15 .rdi (by decide),regs13,regs10,row,← BitVec.ofNat_add]
      have read33 : s33.mem.readSize .q (s33.regs.get .rdi + addr 80) = addr (u64At m (atIndex a i+80)) := by
        rw [ptr33,H33.memory]
        exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+80) 8 by
          have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt he lt;omega)
      have obs33 : accessOf i33 s33 = [⟨false,addr (atIndex a i+80),8⟩] := by
        simp [accessOf,dataAccesses,operandAccess,i33,Ea.addr,Ea.offset]
        simpa [addr] using ptr33
      have val33 : s37.regs.get .r10 = addr (bytes m a i) := by
        rw [set33,read33]
        <;> rfl
      obtain ⟨s41,eq37⟩ : ∃ b, b = step i37 s37 := ⟨_,rfl⟩
      obtain ⟨H41,set37,keep37⟩ := i37Write H37 eq37
      have val37 : s41.regs.get .r10 = addr (limit m a i) := by
        rw [set37,val33]
        rw [limitShift]
        <;> rfl
      have tail := probeLoop he ha i n lt act next _ (first m a i)
        (SeenSize.u64At_lt _ _) rfl s41 H41
        (by rw [keep37 .rax (by decide),keep33 .rax (by decide),keep29 .rax (by decide),regs27,regs23,keep19 .rax (by decide),keep15 .rax (by decide),regs13,regs10,ix])
        (by rw [keep37 .rdi (by decide),keep33 .rdi (by decide),keep29 .rdi (by decide),regs27,regs23,keep19 .rdi (by decide),keep15 .rdi (by decide),regs13,regs10,row])
        (by rw [keep37 .rcx (by decide),keep33 .rcx (by decide),keep29 .rcx (by decide),regs27,regs23,keep19 .rcx (by decide),keep15 .rcx (by decide),regs13,regs10,out])
        (by rw [keep37 .r8 (by decide),keep33 .r8 (by decide),keep29 .r8 (by decide),regs27,regs23,keep19 .r8 (by decide),keep15 .r8 (by decide),regs13,regs10,idVal])
        (by rw [keep37 .r9 (by decide),keep33 .r9 (by decide),val29])
        (by rw [val37])
      have run37 := prepend ha H37 (loaded ha H37) (op := i37) rfl (by decide) eq37 rfl rfl rfl (items := []) rfl tail
      have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by decide) eq33 rfl rfl rfl obs33 run37
      have run29 := prepend ha H29 (loaded ha H29) (op := i29) rfl (by decide) eq29 rfl rfl rfl obs29 run33
      have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by decide) eq27 rfl rfl rfl (items := []) rfl run29
      have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by decide) eq23 rfl rfl rfl (items := []) rfl run27
      have run19 := prepend ha H19 (loaded ha H19) (op := i19) rfl (by decide) eq19 rfl rfl rfl (items := []) rfl run23
      have run15 := prepend ha H15 (loaded ha H15) (op := i15) rfl (by decide) eq15 rfl rfl rfl obs15 run19
      have run13 := prepend ha H13 (loaded ha H13) (op := i13) rfl (by decide) eq13 rfl rfl rfl (items := []) rfl run15
      have run10 := prepend ha H10 (loaded ha H10) (op := i10) rfl (by decide) eq10 rfl rfl rfl obs10 run13
      simp only [List.nil_append,List.cons_append] at run10
      exact run10

    · rw [ite_eq_left act] at H29
      simp only [ite_eq_right act]
      have tail := advance he ha i n next s29 H29
        (by rw [regs27,regs23,keep19 .rax (by decide),keep15 .rax (by decide),regs13,regs10,ix])
        (by rw [regs27,regs23,keep19 .rdi (by decide),keep15 .rdi (by decide),regs13,regs10,row])
        (by rw [regs27,regs23,keep19 .rcx (by decide),keep15 .rcx (by decide),regs13,regs10,out])
        (by rw [regs27,regs23,keep19 .r8 (by decide),keep15 .r8 (by decide),regs13,regs10,idVal])
      have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by decide) eq27 rfl rfl rfl (items := []) rfl tail
      have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by decide) eq23 rfl rfl rfl (items := []) rfl run27
      have run19 := prepend ha H19 (loaded ha H19) (op := i19) rfl (by decide) eq19 rfl rfl rfl (items := []) rfl run23
      have run15 := prepend ha H15 (loaded ha H15) (op := i15) rfl (by decide) eq15 rfl rfl rfl obs15 run19
      have run13 := prepend ha H13 (loaded ha H13) (op := i13) rfl (by decide) eq13 rfl rfl rfl (items := []) rfl run15
      have run10 := prepend ha H10 (loaded ha H10) (op := i10) rfl (by decide) eq10 rfl rfl rfl obs10 run13
      exact run10

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have out : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  have row : s0.regs.get .rdi = addr (atIndex a 0) := by
    simp only [atIndex,Nat.zero_mul,Nat.add_zero]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s2,eq0⟩ : ∃ b, b = step zeroStatus s0 := ⟨_,rfl⟩
  obtain ⟨H2,set0,keep0⟩ := zeroStatusWrite H0 eq0
  have val0 : s2.regs.get .rax = addr 0 := by
    rw [set0]
    <;> rfl
  obtain ⟨s5,eq2⟩ : ∃ b, b = step i2 s2 := ⟨_,rfl⟩
  obtain ⟨H5,set2,keep2⟩ := i2Write H2 eq2
  have ptr2 : s2.regs.get .rdx + addr 0 = addr (a.key+0) := by
    rw [keyPtr ha H2,← BitVec.ofNat_add]
  have read2 : s2.mem.readSize .q (s2.regs.get .rdx + addr 0) = addr (u64At m (a.key+0)) := by
    rw [ptr2,H2.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.key+0) 8 by
      have := he.keyFit;unfold Fits at this ⊢;omega)
  have obs2 : accessOf i2 s2 = [⟨false,addr (a.key+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i2,Ea.addr,Ea.offset]
    simpa [addr] using ptr2
  have val2 : s5.regs.get .r8 = addr (key m a) := by
    rw [set2,read2]
    <;> rfl
  obtain ⟨s8,eq5⟩ : ∃ b, b = step i5 s5 := ⟨_,rfl⟩
  obtain ⟨H8,set5,regs5⟩ := i5Write H5 eq5
  obtain ⟨s10,eq8⟩ : ∃ b, b = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H10,regs8⟩ := jump8 ha H8 eq8 (key m a = 0) (by
    rw [set5,val2]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,← BitVec.toNat_inj,key,word];rfl)
  simp only [ref_eq,trace,accesses]
  by_cases z : key m a = 0
  · rw [ite_eq_left z] at H10
    simp only [ite_eq_left z]
    have tail := miss he ha s10 H10 (by rw [regs8,regs5,keep2 .rcx (by decide),keep0 .rcx (by decide),out])
    have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by decide) eq8 rfl rfl rfl (items := []) rfl tail
    have run5 := prepend ha H5 (loaded ha H5) (op := i5) rfl (by decide) eq5 rfl rfl rfl (items := []) rfl run8
    have run2 := prepend ha H2 (loaded ha H2) (op := i2) rfl (by decide) eq2 rfl rfl rfl obs2 run5
    have run0 := prepend ha H0 (loaded ha H0) (op := zeroStatus) rfl (by decide) eq0 rfl rfl rfl (items := []) rfl run2
    exact run0

  · rw [ite_eq_right z] at H10
    simp only [ite_eq_right z]
    have tail := loop he ha a.count 0 (Nat.zero_add _) s10 H10
      (by rw [regs8,regs5,keep2 .rax (by decide),val0])
      (by rw [regs8,regs5,keep2 .rdi (by decide),keep0 .rdi (by decide),row])
      (by rw [regs8,regs5,keep2 .rcx (by decide),keep0 .rcx (by decide),out])
      (by rw [regs8,regs5,val2])
    have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by decide) eq8 rfl rfl rfl (items := []) rfl tail
    have run5 := prepend ha H5 (loaded ha H5) (op := i5) rfl (by decide) eq5 rfl rfl rfl (items := []) rfl run8
    have run2 := prepend ha H2 (loaded ha H2) (op := i2) rfl (by decide) eq2 rfl rfl rfl obs2 run5
    have run0 := prepend ha H0 (loaded ha H0) (op := zeroStatus) rfl (by decide) eq0 rfl rfl rfl (items := []) rfl run2
    exact run0

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)




def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      (∃ j, j+8 ≤ 32 ∧ x = ⟨false,addr (a.layout+j),8⟩) ∨ x = ⟨false,addr a.key,8⟩

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    simp [exitData] at hx
    exact hx.symm.imp_right Or.inl
  have probe (i : Nat) (lt : i < a.count) (act : active m a i)
      (tail : List DataAccess) (safe : x ∈ tail → okAccess e a x) (k j : Nat)
      (len : limit m a i - j = k) (hx : x ∈ itemsInner e m a i tail j k) : okAccess e a x := by
    induction k generalizing j with
    | zero => exact safe hx
    | succ k ih =>
      simp only [itemsInner,List.mem_cons] at hx
      rcases hx with eq | hx
      · rw [indexEq] at eq
        exact Or.inr (Or.inr (Or.inl ⟨_,fitItem he lt act (by omega : j < limit m a i),eq⟩))
      split at hx
      · exact exit hx
      · exact ih (j+1) (by omega) hx
  have scan (n i : Nat) (total : i+n = a.count)
      (hx : x ∈ items e m a i n) : okAccess e a x := by
    induction n generalizing i with
    | zero =>
      simp only [items,List.mem_cons] at hx
      rcases hx with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,h⟩)))
      · exact exit h
    | succ n ih =>
      have lt : i < a.count := by omega
      have fits := fitAt he lt
      have row (p : Nat) (hp : p+8 ≤ 88)
          (eq : x = ⟨false,addr (atIndex a i+p),8⟩) : okAccess e a x := by
        refine Or.inr (Or.inr (Or.inl ⟨i*a.stride+p,by omega,?_⟩))
        simpa [atIndex,Nat.add_assoc] using eq
      have tail (ht : x ∈ itemsMore e a (items e m a (i+1) n)) : okAccess e a x := by
        rcases List.mem_cons.mp ht with eq | ht
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨24,by decide,eq⟩)))
        · exact ih (i+1) (by omega) ht
      simp only [items,List.mem_cons] at hx
      rcases hx with eq | eq | hx
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,eq⟩)))
      · exact row 32 (by decide) eq
      split at hx
      · rename_i act
        simp only [List.mem_cons] at hx
        rcases hx with eq | eq | hx
        · exact row 40 (by decide) eq
        · exact row 80 (by decide) eq
        · exact probe i lt act _ tail _ _ rfl hx
      · exact tail hx
  simp only [accesses,List.mem_cons] at h
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  split at h
  · exact exit h
  · exact scan _ _ (Nat.zero_add _) h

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


  rcases allowed e m a he x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.count*a.stride))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.layoutFit (by omega : d+j < 32)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (within_of_add he.keyFit (List.mem_range.mp hj)))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




theorem lengthBound (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a := by
  have probe (i : Nat) (tail : Log) (k j : Nat) :
      (pathInner e m a i tail j k).length ≤ tail.length + 3 + 6*k := by
    induction k generalizing j with
    | zero => simp [pathInner]
    | succ k ih =>
      have := ih (j+1)
      simp only [pathInner,List.length_cons]
      split
      · simp [endLog];omega
      · simp only [List.length_cons];omega
  have scan (n i : Nat) (total : i+n = a.count) :
      (path e m a i n).length ≤ (16+6*a.stride)*n+6 := by
    induction n generalizing i with
    | zero => simp [path,endLog]
    | succ n ih =>
      have b := ih (i+1) (by omega)
      simp only [path,Nat.mul_succ,List.length_cons]
      split
      · rename_i act
        have fits := he.listFit i (by omega) act
        have p := probe i (pathMore e a (path e m a (i+1) n)) (limit m a i - first m a i) (first m a i)
        simp only [pathMore,List.length_cons] at p ⊢
        have hb : limit m a i ≤ a.stride := by unfold limit;omega
        omega
      · simp only [pathMore,List.length_cons];omega
  have := scan a.count 0 (Nat.zero_add _)
  simp only [trace,stepBound,List.length_cons]
  split
  · simp [endLog]
  · omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := lengthBound e m a he
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,_,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := bound m a
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref m a)) he.outFits).trans
      (show (addr (ref m a)).toNat = ref m a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref m a) he q hq,ha.2.memory]
            rollback := fun _ _ h => h.elim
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


theorem samePathAt {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (baseEq : e₁.base = e₂.base) (spEq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have ag : Agreement m₁ m₂ a := agree he hm
  have pathEq (i : Nat) (lt : i < a.count) (act : active m₁ a i) (xs ys : Log)
      (same : xs = ys) (k j : Nat) (len : k = limit m₁ a i - j) :
      pathInner e₁ m₁ a i xs j k = pathInner e₂ m₂ a i ys j k := by
    induction k generalizing j with
    | zero => simp only [pathInner,same,endLog,baseEq]
    | succ k ih =>
      have eq := ag.same i lt act j (by omega)
      have next := ih (j+1) (by omega)
      simp only [pathInner,eq,ag.id,next,endLog,baseEq]
  have pathAll (n i : Nat) (total : i+n = a.count) :
      path e₁ m₁ a i n = path e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [path,endLog,baseEq]
    | succ n ih =>
      have lt : i < a.count := by omega
      have tl : pathMore e₁ a (path e₁ m₁ a (i+1) n) =
          pathMore e₂ a (path e₂ m₂ a (i+1) n) := by
        simp only [pathMore,ih (i+1) (by omega),endLog,baseEq]
      by_cases act : active m₁ a i
      · have hd := pathEq i lt act _ _ tl _ (first m₁ a i) rfl
        simp only [path,ite_eq_left act,ite_eq_left ((ag.serving i lt).mp act),
          ← ag.start i lt,← ag.stop i lt,hd,endLog,baseEq]
      · have no := mt (ag.serving i lt).mpr act
        simp only [path,ite_eq_right act,ite_eq_right no,tl,endLog,baseEq]
  have itemsEq (i : Nat) (lt : i < a.count) (act : active m₁ a i) (xs ys : List DataAccess)
      (same : xs = ys) (k j : Nat) (len : k = limit m₁ a i - j) :
      itemsInner e₁ m₁ a i xs j k = itemsInner e₂ m₂ a i ys j k := by
    induction k generalizing j with
    | zero => simp only [itemsInner,same,exitData,spEq]
    | succ k ih =>
      have eq := ag.same i lt act j (by omega)
      have next := ih (j+1) (by omega)
      simp only [itemsInner,eq,ag.id,next,exitData,spEq]
  have itemsAll (n i : Nat) (total : i+n = a.count) :
      items e₁ m₁ a i n = items e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [items,exitData,spEq]
    | succ n ih =>
      have lt : i < a.count := by omega
      have tl : itemsMore e₁ a (items e₁ m₁ a (i+1) n) =
          itemsMore e₂ a (items e₂ m₂ a (i+1) n) := by
        simp only [itemsMore,ih (i+1) (by omega),exitData,spEq]
      by_cases act : active m₁ a i
      · have hd := itemsEq i lt act _ _ tl _ (first m₁ a i) rfl
        simp only [items,ite_eq_left act,ite_eq_left ((ag.serving i lt).mp act),
          ← ag.start i lt,← ag.stop i lt,hd,exitData,spEq]
      · have no := mt (ag.serving i lt).mpr act
        simp only [items,ite_eq_right act,ite_eq_right no,tl,exitData,spEq]
  simp only [trace,accesses,ag.id,pathAll a.count 0 (Nat.zero_add _),
    itemsAll a.count 0 (Nat.zero_add _),endLog,exitData,baseEq,spEq,and_self]


theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a :=
  samePathAt he hp.1 hp.2.2.2.2.2.1 hm

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeServing.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x24000, 0x22000, 0x30000, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.layout)).set .rdx (addr args.key)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (intro i hi;change i < 0 at hi;omega) | (intro hp;change 0 < 0 at hp;omega) | skip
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x24000 32 p ∨ Within 0x22000 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeServing
