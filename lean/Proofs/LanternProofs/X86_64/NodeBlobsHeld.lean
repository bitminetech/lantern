import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.NodeBlobsHeld
import LanternModels.X86_64.lantern_node_blobs_heldImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeBlobsHeld

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBlobsHeld Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_blobs_held.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 28*a.count+16



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .r11) (.reg .rcx), 3⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdx, disp := 8 }), 4⟩
private def atEnd : Instr := ⟨.jcc .ae 90, 2⟩
private def i14 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def i17 : Instr := ⟨.bin .xor .q (.reg .r9) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i20 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def i24 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i28 : Instr := ⟨.bin .or .q (.reg .r9) (.reg .r8), 3⟩
private def i31 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩
private def i35 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 16 }), 4⟩
private abbrev i39 := i28
private def i42 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 24 }), 4⟩
private def i46 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 24 }), 4⟩
private abbrev i50 := i28
private def i53 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 56 }), 4⟩
private def i57 : Instr := ⟨.bin .xor .q (.reg .r8) (.imm (2)), 4⟩
private abbrev i61 := i28
private def i64 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 32 }), 4⟩
private def i68 : Instr := ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩
private def i71 : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 6), 4⟩
private abbrev i75 := i28
private def i78 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def i81 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private def i84 : Instr := ⟨.setcc .e (.reg .r8), 4⟩
private def i88 : Instr := ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
private def i91 : Instr := ⟨.bin .or .q (.reg .r10) (.reg .r8), 3⟩
private def i94 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm (72)), 4⟩
private def i98 : Instr := ⟨.bin .add .q (.reg .rax) (.imm (1)), 4⟩
private def again : Instr := ⟨.jmp (.rel (-96)), 2⟩
private def i104 : Instr := ⟨.mov .d (.reg .rcx) (.imm (64)), 5⟩
private def i109 : Instr := ⟨.bin .sub .q (.reg .rcx) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def i112 : Instr := ⟨.mov .q (.reg .r8) (.imm (-1)), 7⟩
private def i119 : Instr := ⟨.shift .shr .q (.reg .r8) .cl, 3⟩
private def i122 : Instr := ⟨.bin .and .q (.reg .r10) (.reg .r8), 3⟩
private def i127 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
private def i130 : Instr := ⟨.setcc .e (.reg .rax), 3⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .r11 }) (.reg .rax), 3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x49, 0x89, 0xcb]),
   (3, zeroStatus, [0x31, 0xc0]),
   (5, i5, [0x45, 0x31, 0xd2]),
   (8, countCmp, [0x48, 0x3b, 0x42, 0x08]),
   (12, atEnd, [0x73, 0x5a]),
   (14, i14, [0x4c, 0x8b, 0x0f]),
   (17, i17, [0x4c, 0x33, 0x0e]),
   (20, i20, [0x4c, 0x8b, 0x47, 0x08]),
   (24, i24, [0x4c, 0x33, 0x46, 0x08]),
   (28, i28, [0x4d, 0x09, 0xc1]),
   (31, i31, [0x4c, 0x8b, 0x47, 0x10]),
   (35, i35, [0x4c, 0x33, 0x46, 0x10]),
   (39, i39, [0x4d, 0x09, 0xc1]),
   (42, i42, [0x4c, 0x8b, 0x47, 0x18]),
   (46, i46, [0x4c, 0x33, 0x46, 0x18]),
   (50, i50, [0x4d, 0x09, 0xc1]),
   (53, i53, [0x4c, 0x8b, 0x47, 0x38]),
   (57, i57, [0x49, 0x83, 0xf0, 0x02]),
   (61, i61, [0x4d, 0x09, 0xc1]),
   (64, i64, [0x48, 0x8b, 0x4f, 0x20]),
   (68, i68, [0x49, 0x89, 0xc8]),
   (71, i71, [0x49, 0xc1, 0xe8, 0x06]),
   (75, i75, [0x4d, 0x09, 0xc1]),
   (78, i78, [0x45, 0x31, 0xc0]),
   (81, i81, [0x4d, 0x85, 0xc9]),
   (84, i84, [0x41, 0x0f, 0x94, 0xc0]),
   (88, i88, [0x49, 0xd3, 0xe0]),
   (91, i91, [0x4d, 0x09, 0xc2]),
   (94, i94, [0x48, 0x83, 0xc7, 0x48]),
   (98, i98, [0x48, 0x83, 0xc0, 0x01]),
   (102, again, [0xeb, 0xa0]),
   (104, i104, [0xb9, 0x40, 0x00, 0x00, 0x00]),
   (109, i109, [0x48, 0x2b, 0x0a]),
   (112, i112, [0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (119, i119, [0x49, 0xd3, 0xe8]),
   (122, i122, [0x4d, 0x21, 0xc2]),
   (125, zeroStatus, [0x31, 0xc0]),
   (127, i127, [0x4d, 0x39, 0xc2]),
   (130, i130, [0x0f, 0x94, 0xc0]),
   (133, publish, [0x49, 0x89, 0x03]),
   (136, zeroStatus, [0x31, 0xc0]),
   (138, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 139 := by decide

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
      (s.writeMem .q (s.regs.get .r11) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
private def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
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
    (fits : i + op.len ≤ 139) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 139)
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
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .r11 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem zeroStatusStep {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i5Step {s : Cpu} (h : s.ms = none) :
    X86.step i5 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r10 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rdi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 0))) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i24Step {s : Cpu} (h : s.ms = none) :
    X86.step i24 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 8))) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i28Step {s : Cpu} (h : s.ms = none) :
    X86.step i28 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i31Step {s : Cpu} (h : s.ms = none) :
    X86.step i31 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i35Step {s : Cpu} (h : s.ms = none) :
    X86.step i35 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 16))) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 24))) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i53Step {s : Cpu} (h : s.ms = none) :
    X86.step i53 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 56)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ 2#64) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ 2#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i64Step {s : Cpu} (h : s.ms = none) :
    X86.step i64 s =
      (s.setReg .q .rcx ((s.mem.readSize .q (s.regs.get .rdi + addr 32)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s =
      (s.setReg .q .r8 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i78Step {s : Cpu} (h : s.ms = none) :
    X86.step i78 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r8 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i84Step {s : Cpu} (h : s.ms = none) :
    X86.step i84 s =
      (s.setReg .b .r8 (if Cc.eval .e s.flags then 1#64 else 0#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i91Step {s : Cpu} (h : s.ms = none) :
    X86.step i91 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 ||| s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 ||| s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i94Step {s : Cpu} (h : s.ms = none) :
    X86.step i94 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (72#64) s.flags)).setReg .q .rdi (s.regs.get .rdi + 72#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i94,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i98Step {s : Cpu} (h : s.ms = none) :
    X86.step i98 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax (s.regs.get .rax + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step i104 s =
      (s.setReg .d .rcx (64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i109Step {s : Cpu} (h : s.ms = none) :
    X86.step i109 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) ((s.mem.readSize .q (s.regs.get .rdx + addr 0))) s.flags)).setReg .q .rcx (s.regs.get .rcx - (s.mem.readSize .q (s.regs.get .rdx + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i109,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i112Step {s : Cpu} (h : s.ms = none) :
    X86.step i112 s =
      (s.setReg .q .r8 ((-1))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i112,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i122Step {s : Cpu} (h : s.ms = none) :
    X86.step i122 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 &&& s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i122,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i130Step {s : Cpu} (h : s.ms = none) :
    X86.step i130 s =
      (s.setReg .b .rax (if Cc.eval .e s.flags then 1#64 else 0#64)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i130,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rdx + 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]


open Lantern.Proofs.X86_64.lantern_trie_hp
  (byCount byCountR dynamicRStep dynamicStep readCount readCountR shifted shrStep)

private theorem testStep {s : Cpu} (h : s.ms = none) :
    X86.step i81 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem eqStep {s : Cpu} (h : s.ms = none) :
    X86.step i127 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i127,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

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

private theorem i5Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i5 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (0) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i5Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rdi + addr 0))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i24Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i24 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i24Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i28Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.regs.get .r8) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i28Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i31Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i31 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 16))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i31Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i35Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i35 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 16))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i35Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 24))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i46Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 24))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i46Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i53Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i53 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 56))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i53Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i57Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ 2#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i57Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i64Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = ((s.mem.readSize .q (s.regs.get .rdi + addr 32))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i64Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i68Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 >>> (6 : Nat)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have eq : step i71 s = shifted s .shr .r8 6 (s.regs.get .r8 >>> (6 : Nat)) 4 :=
    shrStep s .r8 6 6 4 h.live (by decide) (by decide)
  rw [hb,eq]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (0) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i78Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i81Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i81 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r9 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,testStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i84Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i84 s)
    (zero : s.regs.get .r8 = 0) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (if Cc.eval .e s.flags then 1#64 else 0#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i84Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · change Value.writeView .b (s.regs.get .r8) _ = _
    rw [zero]
    split <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i88Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i88 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 <<< ((s.regs.get .rcx).toNat % 64)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have eq : step i88 s = byCount s ((s.regs.get .rcx).toNat % 64) := dynamicStep s h.live
  rw [hb,eq]
  unfold byCount
  split
  · rename_i hz
    rw [hz]
    simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
    · intro g _ _ _ h8 _ _ _
      cases g <;> first | rfl | exact (h8 rfl).elim
    · intro g hg
      cases g <;> first | rfl | exact (hg rfl).elim
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i91Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i91 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 ||| s.regs.get .r8) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i91Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i94Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i94 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + 72#64) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i94Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i98Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i98 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i98Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i104 s) :
    At e b (i+5) mem ∧ b.regs.get .rcx = (64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i104Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i109Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i109 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (s.mem.readSize .q (s.regs.get .rdx + addr 0))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i109Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i112Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i112 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (BitVec.allOnes 64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i112Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i119Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i119 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 >>> ((s.regs.get .rcx).toNat % 64)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have eq : step i119 s = byCountR s ((s.regs.get .rcx).toNat % 64) := dynamicRStep s h.live
  rw [hb,eq]
  unfold byCountR
  split
  · rename_i hz
    rw [hz]
    simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
    · intro g _ _ _ h8 _ _ _
      cases g <;> first | rfl | exact (h8 rfl).elim
    · intro g hg
      cases g <;> first | rfl | exact (hg rfl).elim
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i122Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i122 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 &&& s.regs.get .r8) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i122Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i127Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i127 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r10 = s.regs.get .r8) ∧ b.regs = s.regs := by
  rw [hb,eqStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact cc_eq _ _ _

private theorem i130Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i130 s)
    (zero : s.regs.get .rax = 0) :
    At e b (i+3) mem ∧ b.regs.get .rax = (if Cc.eval .e s.flags then 1#64 else 0#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i130Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · change Value.writeView .b (s.regs.get .rax) _ = _
    rw [zero]
    split <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (outArg : s.regs.get .r11 = addr a.out) (val : s.regs.get .rax = addr v) :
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
  [(e.base+133,publish),(e.base+136,zeroStatus),(e.base+138,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 133 e.cpu.mem)
    (out : b.regs.get .r11 = addr a.out) (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 133 v b c B hc out val
  obtain ⟨D,z,_⟩ := zeroStatusWrite C hd
  have last := done he ha v 138 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 102 e.cpu.mem) (ht : t = step again s) :
    At e t 8 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-96) = e.base + addr 8 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-96)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨8,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-96) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdx = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 2 (by simp [argsList]))

private theorem rootPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.root :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 1 (by simp [argsList]))

private theorem checkCount {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (le : i ≤ a.count) (s b t : Cpu) (h : At e s 8 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (hb : b = step countCmp s) (ht : t = step atEnd b) :
    At e b 12 e.cpu.mem ∧ At e t (if a.count ≤ i then 104 else 14) e.cpu.mem ∧
    t.regs = s.regs ∧ accessOf countCmp s = [⟨false,addr (a.query+8),8⟩] := by
  have B : At e b 12 e.cpu.mem := by
    rw [hb,countCmpStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rdx + 8 = addr (a.query+8) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rdx+8) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+8) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ae.eval b.flags = decide (a.count ≤ i) := by
    rw [hb,countCmpStep h.live,ix,val]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    have bound := countBound he
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.not_lt,decide_eq_true_eq]
  have fall : b.rip + addr 2 = e.base + addr 14 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 90 = e.base + addr 104 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 90) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨104,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ i then e.base+addr 104 else e.base+addr 14} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ i then 104 else 14) e.cpu.mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  refine ⟨B,T,?_,?_⟩
  · rw [eq,hb,countCmpStep h.live]; rfl
  · simp [accessOf,dataAccesses,operandAccess,countCmp,Ea.addr,Ea.offset]
    exact loc


def path (e : Env) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+addr 8,countCmp) :: (e.base+addr 12,atEnd) :: (e.base+addr 104,i104) :: (e.base+addr 109,i109) :: (e.base+addr 112,i112) ::
      (e.base+addr 119,i119) :: (e.base+addr 122,i122) :: (e.base+addr 125,zeroStatus) ::
      (e.base+addr 127,i127) :: (e.base+addr 130,i130) :: endLog e
  | i, n+1 => (e.base+addr 8,countCmp) :: (e.base+addr 12,atEnd) :: (e.base+addr 14,i14) ::
      (e.base+addr 17,i17) :: (e.base+addr 20,i20) :: (e.base+addr 24,i24) ::
      (e.base+addr 28,i28) :: (e.base+addr 31,i31) :: (e.base+addr 35,i35) ::
      (e.base+addr 39,i39) :: (e.base+addr 42,i42) :: (e.base+addr 46,i46) ::
      (e.base+addr 50,i50) :: (e.base+addr 53,i53) :: (e.base+addr 57,i57) ::
      (e.base+addr 61,i61) :: (e.base+addr 64,i64) :: (e.base+addr 68,i68) ::
      (e.base+addr 71,i71) :: (e.base+addr 75,i75) :: (e.base+addr 78,i78) ::
      (e.base+addr 81,i81) :: (e.base+addr 84,i84) :: (e.base+addr 88,i88) ::
      (e.base+addr 91,i91) :: (e.base+addr 94,i94) :: (e.base+addr 98,i98) ::
      (e.base+addr 102,again) :: path e a (i+1) n

def items (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (a.query+8),8⟩ :: ⟨false,addr (a.query+0),8⟩ :: exitData e a
  | i, n+1 => ⟨false,addr (a.query+8),8⟩ :: ⟨false,addr (atIndex a i+0),8⟩ :: ⟨false,addr (a.root+0),8⟩ ::
      ⟨false,addr (atIndex a i+8),8⟩ :: ⟨false,addr (a.root+8),8⟩ :: ⟨false,addr (atIndex a i+16),8⟩ ::
      ⟨false,addr (a.root+16),8⟩ :: ⟨false,addr (atIndex a i+24),8⟩ :: ⟨false,addr (a.root+24),8⟩ ::
      ⟨false,addr (atIndex a i+56),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 8 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    s.regs.get .r11 = addr a.out → ∀ w, s.regs.get .r10 = w →
    Runs e a s (search m a i n w) (path e a i n) (items e a i n)

private theorem conclude {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s104 : Cpu) (H104 : At e s104 104 e.cpu.mem) (out : s104.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s104.regs.get .r10 = acc) :
    Runs e a s104 (answer m a acc) ((e.base+addr 104,i104) :: (e.base+addr 109,i109) :: (e.base+addr 112,i112) ::
      (e.base+addr 119,i119) :: (e.base+addr 122,i122) :: (e.base+addr 125,zeroStatus) ::
      (e.base+addr 127,i127) :: (e.base+addr 130,i130) :: endLog e) (⟨false,addr (a.query+0),8⟩ :: exitData e a) := by
  obtain ⟨s109,eq104⟩ : ∃ b, b = step i104 s104 := ⟨_,rfl⟩
  obtain ⟨H109,set104,keep104⟩ := i104Write H104 eq104
  have val104 : s109.regs.get .rcx = 64#64 := by
    rw [set104]
    <;> rfl
  obtain ⟨s112,eq109⟩ : ∃ b, b = step i109 s109 := ⟨_,rfl⟩
  obtain ⟨H112,set109,keep109⟩ := i109Write H109 eq109
  have ptr109 : s109.regs.get .rdx + addr 0 = addr (a.query+0) := by
    rw [query ha H109,← BitVec.ofNat_add]
  have read109 : s109.mem.readSize .q (s109.regs.get .rdx + addr 0) = addr (u64At m (a.query+0)) := by
    rw [ptr109,H109.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+0) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs109 : accessOf i109 s109 = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i109,Ea.addr,Ea.offset]
    simpa [addr] using ptr109
  have val109 : s112.regs.get .rcx = 64#64 - addr (wanted m a) := by
    rw [set109,read109,val104]
    <;> rfl
  obtain ⟨s119,eq112⟩ : ∃ b, b = step i112 s112 := ⟨_,rfl⟩
  obtain ⟨H119,set112,keep112⟩ := i112Write H112 eq112
  have val112 : s119.regs.get .r8 = BitVec.allOnes 64 := by
    rw [set112]
    <;> rfl
  obtain ⟨s122,eq119⟩ : ∃ b, b = step i119 s119 := ⟨_,rfl⟩
  obtain ⟨H122,set119,keep119⟩ := i119Write H119 eq119
  have val119 : s122.regs.get .r8 = mask m a := by
    rw [set119,val112,keep112 .rcx (by decide),val109]
    rw [leftShift he]
    <;> rfl
  obtain ⟨s125,eq122⟩ : ∃ b, b = step i122 s122 := ⟨_,rfl⟩
  obtain ⟨H125,set122,keep122⟩ := i122Write H122 eq122
  have val122 : s125.regs.get .r10 = acc &&& mask m a := by
    rw [set122,keep119 .r10 (by decide),keep112 .r10 (by decide),keep109 .r10 (by decide),keep104 .r10 (by decide),bits,val119]
    <;> rfl
  obtain ⟨s127,eq125⟩ : ∃ b, b = step zeroStatus s125 := ⟨_,rfl⟩
  obtain ⟨H127,set125,keep125⟩ := zeroStatusWrite H125 eq125
  have val125 : s127.regs.get .rax = 0 := by
    rw [set125]
    <;> rfl
  obtain ⟨s130,eq127⟩ : ∃ b, b = step i127 s127 := ⟨_,rfl⟩
  obtain ⟨H130,set127,regs127⟩ := i127Write H127 eq127
  obtain ⟨s133,eq130⟩ : ∃ b, b = step i130 s130 := ⟨_,rfl⟩
  obtain ⟨H133,set130,keep130⟩ := i130Write H130 eq130 (by rw [regs127,val125])
  have val130 : s133.regs.get .rax = addr (answer m a acc) := by
    rw [set130,set127,keep125 .r10 (by decide),val122,keep125 .r8 (by decide),keep122 .r8 (by decide),val119]
    simp only [decide_eq_true_eq,answer]
    split
    <;> rfl
  have tail := finish he ha s133 H133 (by rw [keep130 .r11 (by decide),regs127,keep125 .r11 (by decide),keep122 .r11 (by decide),keep119 .r11 (by decide),keep112 .r11 (by decide),keep109 .r11 (by decide),keep104 .r11 (by decide),out]) _ val130
  have run130 := prepend ha H130 (loaded ha H130) (op := i130) rfl (by decide) eq130 rfl rfl rfl (items := []) rfl tail
  have run127 := prepend ha H127 (loaded ha H127) (op := i127) rfl (by decide) eq127 rfl rfl rfl (items := []) rfl run130
  have run125 := prepend ha H125 (loaded ha H125) (op := zeroStatus) rfl (by decide) eq125 rfl rfl rfl (items := []) rfl run127
  have run122 := prepend ha H122 (loaded ha H122) (op := i122) rfl (by decide) eq122 rfl rfl rfl (items := []) rfl run125
  have run119 := prepend ha H119 (loaded ha H119) (op := i119) rfl (by decide) eq119 rfl rfl rfl (items := []) rfl run122
  have run112 := prepend ha H112 (loaded ha H112) (op := i112) rfl (by decide) eq112 rfl rfl rfl (items := []) rfl run119
  have run109 := prepend ha H109 (loaded ha H109) (op := i109) rfl (by decide) eq109 rfl rfl rfl obs109 run112
  have run104 := prepend ha H104 (loaded ha H104) (op := i104) rfl (by decide) eq104 rfl rfl rfl (items := []) rfl run109
  exact run104

private theorem scan91 {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (_lt : i < a.count) (next : Chain e m a (i+1) n)
    (s91 : Cpu) (H91 : At e s91 91 e.cpu.mem) (ix : s91.regs.get .rax = addr i)
    (row : s91.regs.get .rdi = addr (atIndex a i)) (out : s91.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s91.regs.get .r10 = acc)
    (scratch : s91.regs.get .r8 = bit m a i) :
    Runs e a s91 (search m a i (n+1) acc)
      ((e.base+addr 91,i91) :: (e.base+addr 94,i94) :: (e.base+addr 98,i98) ::
      (e.base+addr 102,again) :: path e a (i+1) n)
      (items e a (i+1) n) := by
  obtain ⟨s94,eq91⟩ : ∃ b, b = step i91 s91 := ⟨_,rfl⟩
  obtain ⟨H94,set91,keep91⟩ := i91Write H91 eq91
  have val91 : s94.regs.get .r10 = acc ||| bit m a i := by
    rw [set91,bits,scratch]
    <;> rfl
  obtain ⟨s98,eq94⟩ : ∃ b, b = step i94 s94 := ⟨_,rfl⟩
  obtain ⟨H98,set94,keep94⟩ := i94Write H94 eq94
  have val94 : s98.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [set94,keep91 .rdi (by decide),row]
    rw [show 72#64 = addr a.stride from rfl,← BitVec.ofNat_add,nextIndex]
    <;> rfl
  obtain ⟨s102,eq98⟩ : ∃ b, b = step i98 s98 := ⟨_,rfl⟩
  obtain ⟨H102,set98,keep98⟩ := i98Write H98 eq98
  have val98 : s102.regs.get .rax = addr (i+1) := by
    rw [set98,keep94 .rax (by decide),keep91 .rax (by decide),ix]
    rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s8,eq102⟩ : ∃ b, b = step again s102 := ⟨_,rfl⟩
  obtain ⟨H8,regs102⟩ := back ha H102 eq102
  have tail := next s8 H8
    (by rw [regs102,val98]) (by rw [regs102,keep98 .rdi (by decide),val94])
    (by rw [regs102,keep98 .r11 (by decide),keep94 .r11 (by decide),keep91 .r11 (by decide),out])
    (acc ||| bit m a i) (by rw [regs102,keep98 .r10 (by decide),keep94 .r10 (by decide),val91])
  rw [more]
  have run102 := prepend ha H102 (loaded ha H102) (op := again) rfl (by decide) eq102 rfl rfl rfl (items := []) rfl tail
  have run98 := prepend ha H98 (loaded ha H98) (op := i98) rfl (by decide) eq98 rfl rfl rfl (items := []) rfl run102
  have run94 := prepend ha H94 (loaded ha H94) (op := i94) rfl (by decide) eq94 rfl rfl rfl (items := []) rfl run98
  have run91 := prepend ha H91 (loaded ha H91) (op := i91) rfl (by decide) eq91 rfl rfl rfl (items := []) rfl run94
  exact run91

private theorem scan78 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s78 : Cpu) (H78 : At e s78 78 e.cpu.mem) (ix : s78.regs.get .rax = addr i)
    (row : s78.regs.get .rdi = addr (atIndex a i)) (out : s78.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s78.regs.get .r10 = acc)
    (diff : s78.regs.get .r9 = mismatch m a i) (idx : s78.regs.get .rcx = indexWord m a i) :
    Runs e a s78 (search m a i (n+1) acc)
      ((e.base+addr 78,i78) :: (e.base+addr 81,i81) :: (e.base+addr 84,i84) ::
      (e.base+addr 88,i88) :: (e.base+addr 91,i91) :: (e.base+addr 94,i94) ::
      (e.base+addr 98,i98) :: (e.base+addr 102,again) :: path e a (i+1) n)
      (items e a (i+1) n) := by
  obtain ⟨s81,eq78⟩ : ∃ b, b = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H81,set78,keep78⟩ := i78Write H78 eq78
  have val78 : s81.regs.get .r8 = 0 := by
    rw [set78]
    <;> rfl
  obtain ⟨s84,eq81⟩ : ∃ b, b = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H84,set81,regs81⟩ := i81Write H81 eq81
  obtain ⟨s88,eq84⟩ : ∃ b, b = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H88,set84,keep84⟩ := i84Write H84 eq84 (by rw [regs81,val78])
  have val84 : s88.regs.get .r8 = if mismatch m a i = 0#64 then 1#64 else 0#64 := by
    rw [set84,set81,keep78 .r9 (by decide),diff]
    simp only [decide_eq_true_eq]
    <;> rfl
  obtain ⟨s91,eq88⟩ : ∃ b, b = step i88 s88 := ⟨_,rfl⟩
  obtain ⟨H91,set88,keep88⟩ := i88Write H88 eq88
  have val88 : s91.regs.get .r8 = bit m a i := by
    rw [set88,val84,keep84 .rcx (by decide),regs81,keep78 .rcx (by decide),idx]
    <;> rfl
  have tail := scan91 he ha i n lt next s91 H91
    (by rw [keep88 .rax (by decide),keep84 .rax (by decide),regs81,keep78 .rax (by decide),ix])
    (by rw [keep88 .rdi (by decide),keep84 .rdi (by decide),regs81,keep78 .rdi (by decide),row])
    (by rw [keep88 .r11 (by decide),keep84 .r11 (by decide),regs81,keep78 .r11 (by decide),out])
    acc (by rw [keep88 .r10 (by decide),keep84 .r10 (by decide),regs81,keep78 .r10 (by decide),bits])
    (by rw [val88])
  have run88 := prepend ha H88 (loaded ha H88) (op := i88) rfl (by decide) eq88 rfl rfl rfl (items := []) rfl tail
  have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by decide) eq84 rfl rfl rfl (items := []) rfl run88
  have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by decide) eq81 rfl rfl rfl (items := []) rfl run84
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by decide) eq78 rfl rfl rfl (items := []) rfl run81
  exact run78

private theorem scan64 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s64 : Cpu) (H64 : At e s64 64 e.cpu.mem) (ix : s64.regs.get .rax = addr i)
    (row : s64.regs.get .rdi = addr (atIndex a i)) (out : s64.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s64.regs.get .r10 = acc)
    (diff : s64.regs.get .r9 = rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64)) :
    Runs e a s64 (search m a i (n+1) acc)
      ((e.base+addr 64,i64) :: (e.base+addr 68,i68) :: (e.base+addr 71,i71) ::
      (e.base+addr 75,i75) :: (e.base+addr 78,i78) :: (e.base+addr 81,i81) ::
      (e.base+addr 84,i84) :: (e.base+addr 88,i88) :: (e.base+addr 91,i91) ::
      (e.base+addr 94,i94) :: (e.base+addr 98,i98) :: (e.base+addr 102,again) ::
      path e a (i+1) n)
      (⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n) := by
  obtain ⟨s68,eq64⟩ : ∃ b, b = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H68,set64,keep64⟩ := i64Write H64 eq64
  have ptr64 : s64.regs.get .rdi + addr 32 = addr (atIndex a i+32) := by
    rw [row,← BitVec.ofNat_add]
  have read64 : s64.mem.readSize .q (s64.regs.get .rdi + addr 32) = addr (u64At m (atIndex a i+32)) := by
    rw [ptr64,H64.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+32) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs64 : accessOf i64 s64 = [⟨false,addr (atIndex a i+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i64,Ea.addr,Ea.offset]
    simpa [addr] using ptr64
  have val64 : s68.regs.get .rcx = indexWord m a i := by
    rw [set64,read64]
    <;> rfl
  obtain ⟨s71,eq68⟩ : ∃ b, b = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H71,set68,keep68⟩ := i68Write H68 eq68
  have val68 : s71.regs.get .r8 = indexWord m a i := by
    rw [set68,val64]
    <;> rfl
  obtain ⟨s75,eq71⟩ : ∃ b, b = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H75,set71,keep71⟩ := i71Write H71 eq71
  have val71 : s75.regs.get .r8 = indexWord m a i >>> (6 : Nat) := by
    rw [set71,val68]
    <;> rfl
  obtain ⟨s78,eq75⟩ : ∃ b, b = step i75 s75 := ⟨_,rfl⟩
  obtain ⟨H78,set75,keep75⟩ := i28Write H75 eq75
  have val75 : s78.regs.get .r9 = mismatch m a i := by
    rw [set75,keep71 .r9 (by decide),keep68 .r9 (by decide),keep64 .r9 (by decide),diff,val71]
    <;> rfl
  have tail := scan78 he ha i n lt next s78 H78
    (by rw [keep75 .rax (by decide),keep71 .rax (by decide),keep68 .rax (by decide),keep64 .rax (by decide),ix])
    (by rw [keep75 .rdi (by decide),keep71 .rdi (by decide),keep68 .rdi (by decide),keep64 .rdi (by decide),row])
    (by rw [keep75 .r11 (by decide),keep71 .r11 (by decide),keep68 .r11 (by decide),keep64 .r11 (by decide),out])
    acc (by rw [keep75 .r10 (by decide),keep71 .r10 (by decide),keep68 .r10 (by decide),keep64 .r10 (by decide),bits])
    (by rw [val75]) (by rw [keep75 .rcx (by decide),keep71 .rcx (by decide),keep68 .rcx (by decide),val64])
  have run75 := prepend ha H75 (loaded ha H75) (op := i75) rfl (by decide) eq75 rfl rfl rfl (items := []) rfl tail
  have run71 := prepend ha H71 (loaded ha H71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run75
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by decide) eq64 rfl rfl rfl obs64 run68
  exact run64

private theorem scan53 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s53 : Cpu) (H53 : At e s53 53 e.cpu.mem) (ix : s53.regs.get .rax = addr i)
    (row : s53.regs.get .rdi = addr (atIndex a i)) (out : s53.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s53.regs.get .r10 = acc)
    (diff : s53.regs.get .r9 = rootDiff m (atIndex a i) a.root) :
    Runs e a s53 (search m a i (n+1) acc)
      ((e.base+addr 53,i53) :: (e.base+addr 57,i57) :: (e.base+addr 61,i61) ::
      (e.base+addr 64,i64) :: (e.base+addr 68,i68) :: (e.base+addr 71,i71) ::
      (e.base+addr 75,i75) :: (e.base+addr 78,i78) :: (e.base+addr 81,i81) ::
      (e.base+addr 84,i84) :: (e.base+addr 88,i88) :: (e.base+addr 91,i91) ::
      (e.base+addr 94,i94) :: (e.base+addr 98,i98) :: (e.base+addr 102,again) ::
      path e a (i+1) n)
      (⟨false,addr (atIndex a i+56),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n) := by
  obtain ⟨s57,eq53⟩ : ∃ b, b = step i53 s53 := ⟨_,rfl⟩
  obtain ⟨H57,set53,keep53⟩ := i53Write H53 eq53
  have ptr53 : s53.regs.get .rdi + addr 56 = addr (atIndex a i+56) := by
    rw [row,← BitVec.ofNat_add]
  have read53 : s53.mem.readSize .q (s53.regs.get .rdi + addr 56) = addr (u64At m (atIndex a i+56)) := by
    rw [ptr53,H53.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+56) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs53 : accessOf i53 s53 = [⟨false,addr (atIndex a i+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i53,Ea.addr,Ea.offset]
    simpa [addr] using ptr53
  have val53 : s57.regs.get .r8 = addr (u64At m (atIndex a i+56)) := by
    rw [set53,read53]
    <;> rfl
  obtain ⟨s61,eq57⟩ : ∃ b, b = step i57 s57 := ⟨_,rfl⟩
  obtain ⟨H61,set57,keep57⟩ := i57Write H57 eq57
  have val57 : s61.regs.get .r8 = (addr (u64At m (atIndex a i + 56)) ^^^ 2#64) := by
    rw [set57,val53]
    <;> rfl
  obtain ⟨s64,eq61⟩ : ∃ b, b = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H64,set61,keep61⟩ := i28Write H61 eq61
  have val61 : s64.regs.get .r9 = rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64) := by
    rw [set61,keep57 .r9 (by decide),keep53 .r9 (by decide),diff,val57]
    <;> rfl
  have tail := scan64 he ha i n lt next s64 H64
    (by rw [keep61 .rax (by decide),keep57 .rax (by decide),keep53 .rax (by decide),ix])
    (by rw [keep61 .rdi (by decide),keep57 .rdi (by decide),keep53 .rdi (by decide),row])
    (by rw [keep61 .r11 (by decide),keep57 .r11 (by decide),keep53 .r11 (by decide),out])
    acc (by rw [keep61 .r10 (by decide),keep57 .r10 (by decide),keep53 .r10 (by decide),bits])
    (by rw [val61])
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by decide) eq61 rfl rfl rfl (items := []) rfl tail
  have run57 := prepend ha H57 (loaded ha H57) (op := i57) rfl (by decide) eq57 rfl rfl rfl (items := []) rfl run61
  have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by decide) eq53 rfl rfl rfl obs53 run57
  exact run53

private theorem scan31 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s31 : Cpu) (H31 : At e s31 31 e.cpu.mem) (ix : s31.regs.get .rax = addr i)
    (row : s31.regs.get .rdi = addr (atIndex a i)) (out : s31.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s31.regs.get .r10 = acc)
    (diff : s31.regs.get .r9 = (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8))) :
    Runs e a s31 (search m a i (n+1) acc)
      ((e.base+addr 31,i31) :: (e.base+addr 35,i35) :: (e.base+addr 39,i39) ::
      (e.base+addr 42,i42) :: (e.base+addr 46,i46) :: (e.base+addr 50,i50) ::
      (e.base+addr 53,i53) :: (e.base+addr 57,i57) :: (e.base+addr 61,i61) ::
      (e.base+addr 64,i64) :: (e.base+addr 68,i68) :: (e.base+addr 71,i71) ::
      (e.base+addr 75,i75) :: (e.base+addr 78,i78) :: (e.base+addr 81,i81) ::
      (e.base+addr 84,i84) :: (e.base+addr 88,i88) :: (e.base+addr 91,i91) ::
      (e.base+addr 94,i94) :: (e.base+addr 98,i98) :: (e.base+addr 102,again) ::
      path e a (i+1) n)
      (⟨false,addr (atIndex a i+16),8⟩ :: ⟨false,addr (a.root+16),8⟩ :: ⟨false,addr (atIndex a i+24),8⟩ ::
      ⟨false,addr (a.root+24),8⟩ :: ⟨false,addr (atIndex a i+56),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ ::
      items e a (i+1) n) := by
  obtain ⟨s35,eq31⟩ : ∃ b, b = step i31 s31 := ⟨_,rfl⟩
  obtain ⟨H35,set31,keep31⟩ := i31Write H31 eq31
  have ptr31 : s31.regs.get .rdi + addr 16 = addr (atIndex a i+16) := by
    rw [row,← BitVec.ofNat_add]
  have read31 : s31.mem.readSize .q (s31.regs.get .rdi + addr 16) = addr (u64At m (atIndex a i+16)) := by
    rw [ptr31,H31.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+16) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs31 : accessOf i31 s31 = [⟨false,addr (atIndex a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i31,Ea.addr,Ea.offset]
    simpa [addr] using ptr31
  have val31 : s35.regs.get .r8 = addr (u64At m (atIndex a i+16)) := by
    rw [set31,read31]
    <;> rfl
  obtain ⟨s39,eq35⟩ : ∃ b, b = step i35 s35 := ⟨_,rfl⟩
  obtain ⟨H39,set35,keep35⟩ := i35Write H35 eq35
  have ptr35 : s35.regs.get .rsi + addr 16 = addr (a.root+16) := by
    rw [rootPtr ha H35,← BitVec.ofNat_add]
  have read35 : s35.mem.readSize .q (s35.regs.get .rsi + addr 16) = addr (u64At m (a.root+16)) := by
    rw [ptr35,H35.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+16) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs35 : accessOf i35 s35 = [⟨false,addr (a.root+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset]
    simpa [addr] using ptr35
  have val35 : s39.regs.get .r8 = lane m (atIndex a i + 16) (a.root+16) := by
    rw [set35,read35,val31]
    <;> rfl
  obtain ⟨s42,eq39⟩ : ∃ b, b = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H42,set39,keep39⟩ := i28Write H39 eq39
  have val39 : s42.regs.get .r9 = ((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) := by
    rw [set39,keep35 .r9 (by decide),keep31 .r9 (by decide),diff,val35]
    <;> rfl
  obtain ⟨s46,eq42⟩ : ∃ b, b = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H46,set42,keep42⟩ := i42Write H42 eq42
  have ptr42 : s42.regs.get .rdi + addr 24 = addr (atIndex a i+24) := by
    rw [keep39 .rdi (by decide),keep35 .rdi (by decide),keep31 .rdi (by decide),row,← BitVec.ofNat_add]
  have read42 : s42.mem.readSize .q (s42.regs.get .rdi + addr 24) = addr (u64At m (atIndex a i+24)) := by
    rw [ptr42,H42.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+24) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs42 : accessOf i42 s42 = [⟨false,addr (atIndex a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i42,Ea.addr,Ea.offset]
    simpa [addr] using ptr42
  have val42 : s46.regs.get .r8 = addr (u64At m (atIndex a i+24)) := by
    rw [set42,read42]
    <;> rfl
  obtain ⟨s50,eq46⟩ : ∃ b, b = step i46 s46 := ⟨_,rfl⟩
  obtain ⟨H50,set46,keep46⟩ := i46Write H46 eq46
  have ptr46 : s46.regs.get .rsi + addr 24 = addr (a.root+24) := by
    rw [rootPtr ha H46,← BitVec.ofNat_add]
  have read46 : s46.mem.readSize .q (s46.regs.get .rsi + addr 24) = addr (u64At m (a.root+24)) := by
    rw [ptr46,H46.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+24) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs46 : accessOf i46 s46 = [⟨false,addr (a.root+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset]
    simpa [addr] using ptr46
  have val46 : s50.regs.get .r8 = lane m (atIndex a i + 24) (a.root+24) := by
    rw [set46,read46,val42]
    <;> rfl
  obtain ⟨s53,eq50⟩ : ∃ b, b = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H53,set50,keep50⟩ := i28Write H50 eq50
  have val50 : s53.regs.get .r9 = rootDiff m (atIndex a i) a.root := by
    rw [set50,keep46 .r9 (by decide),keep42 .r9 (by decide),val39,val46]
    <;> rfl
  have tail := scan53 he ha i n lt next s53 H53
    (by rw [keep50 .rax (by decide),keep46 .rax (by decide),keep42 .rax (by decide),keep39 .rax (by decide),keep35 .rax (by decide),keep31 .rax (by decide),ix])
    (by rw [keep50 .rdi (by decide),keep46 .rdi (by decide),keep42 .rdi (by decide),keep39 .rdi (by decide),keep35 .rdi (by decide),keep31 .rdi (by decide),row])
    (by rw [keep50 .r11 (by decide),keep46 .r11 (by decide),keep42 .r11 (by decide),keep39 .r11 (by decide),keep35 .r11 (by decide),keep31 .r11 (by decide),out])
    acc (by rw [keep50 .r10 (by decide),keep46 .r10 (by decide),keep42 .r10 (by decide),keep39 .r10 (by decide),keep35 .r10 (by decide),keep31 .r10 (by decide),bits])
    (by rw [val50])
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) rfl (by decide) eq50 rfl rfl rfl (items := []) rfl tail
  have run46 := prepend ha H46 (loaded ha H46) (op := i46) rfl (by decide) eq46 rfl rfl rfl obs46 run50
  have run42 := prepend ha H42 (loaded ha H42) (op := i42) rfl (by decide) eq42 rfl rfl rfl obs42 run46
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by decide) eq39 rfl rfl rfl (items := []) rfl run42
  have run35 := prepend ha H35 (loaded ha H35) (op := i35) rfl (by decide) eq35 rfl rfl rfl obs35 run39
  have run31 := prepend ha H31 (loaded ha H31) (op := i31) rfl (by decide) eq31 rfl rfl rfl obs31 run35
  exact run31

private theorem scan14 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s14 : Cpu) (H14 : At e s14 14 e.cpu.mem) (ix : s14.regs.get .rax = addr i)
    (row : s14.regs.get .rdi = addr (atIndex a i)) (out : s14.regs.get .r11 = addr a.out)
    (acc : Val) (bits : s14.regs.get .r10 = acc) :
    Runs e a s14 (search m a i (n+1) acc)
      ((e.base+addr 14,i14) :: (e.base+addr 17,i17) :: (e.base+addr 20,i20) ::
      (e.base+addr 24,i24) :: (e.base+addr 28,i28) :: (e.base+addr 31,i31) ::
      (e.base+addr 35,i35) :: (e.base+addr 39,i39) :: (e.base+addr 42,i42) ::
      (e.base+addr 46,i46) :: (e.base+addr 50,i50) :: (e.base+addr 53,i53) ::
      (e.base+addr 57,i57) :: (e.base+addr 61,i61) :: (e.base+addr 64,i64) ::
      (e.base+addr 68,i68) :: (e.base+addr 71,i71) :: (e.base+addr 75,i75) ::
      (e.base+addr 78,i78) :: (e.base+addr 81,i81) :: (e.base+addr 84,i84) ::
      (e.base+addr 88,i88) :: (e.base+addr 91,i91) :: (e.base+addr 94,i94) ::
      (e.base+addr 98,i98) :: (e.base+addr 102,again) :: path e a (i+1) n)
      (⟨false,addr (atIndex a i+0),8⟩ :: ⟨false,addr (a.root+0),8⟩ :: ⟨false,addr (atIndex a i+8),8⟩ ::
      ⟨false,addr (a.root+8),8⟩ :: ⟨false,addr (atIndex a i+16),8⟩ :: ⟨false,addr (a.root+16),8⟩ ::
      ⟨false,addr (atIndex a i+24),8⟩ :: ⟨false,addr (a.root+24),8⟩ :: ⟨false,addr (atIndex a i+56),8⟩ ::
      ⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n) := by
  obtain ⟨s17,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H17,set14,keep14⟩ := i14Write H14 eq14
  have ptr14 : s14.regs.get .rdi + addr 0 = addr (atIndex a i+0) := by
    rw [row,← BitVec.ofNat_add]
  have read14 : s14.mem.readSize .q (s14.regs.get .rdi + addr 0) = addr (u64At m (atIndex a i+0)) := by
    rw [ptr14,H14.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+0) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs14 : accessOf i14 s14 = [⟨false,addr (atIndex a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset]
    simpa [addr] using ptr14
  have val14 : s17.regs.get .r9 = addr (u64At m (atIndex a i+0)) := by
    rw [set14,read14]
    <;> rfl
  obtain ⟨s20,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H20,set17,keep17⟩ := i17Write H17 eq17
  have ptr17 : s17.regs.get .rsi + addr 0 = addr (a.root+0) := by
    rw [rootPtr ha H17,← BitVec.ofNat_add]
  have read17 : s17.mem.readSize .q (s17.regs.get .rsi + addr 0) = addr (u64At m (a.root+0)) := by
    rw [ptr17,H17.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+0) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs17 : accessOf i17 s17 = [⟨false,addr (a.root+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset]
    simpa [addr] using ptr17
  have val17 : s20.regs.get .r9 = lane m (atIndex a i) a.root := by
    rw [set17,read17,val14]
    <;> rfl
  obtain ⟨s24,eq20⟩ : ∃ b, b = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H24,set20,keep20⟩ := i20Write H20 eq20
  have ptr20 : s20.regs.get .rdi + addr 8 = addr (atIndex a i+8) := by
    rw [keep17 .rdi (by decide),keep14 .rdi (by decide),row,← BitVec.ofNat_add]
  have read20 : s20.mem.readSize .q (s20.regs.get .rdi + addr 8) = addr (u64At m (atIndex a i+8)) := by
    rw [ptr20,H20.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+8) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs20 : accessOf i20 s20 = [⟨false,addr (atIndex a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset]
    simpa [addr] using ptr20
  have val20 : s24.regs.get .r8 = addr (u64At m (atIndex a i+8)) := by
    rw [set20,read20]
    <;> rfl
  obtain ⟨s28,eq24⟩ : ∃ b, b = step i24 s24 := ⟨_,rfl⟩
  obtain ⟨H28,set24,keep24⟩ := i24Write H24 eq24
  have ptr24 : s24.regs.get .rsi + addr 8 = addr (a.root+8) := by
    rw [rootPtr ha H24,← BitVec.ofNat_add]
  have read24 : s24.mem.readSize .q (s24.regs.get .rsi + addr 8) = addr (u64At m (a.root+8)) := by
    rw [ptr24,H24.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+8) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs24 : accessOf i24 s24 = [⟨false,addr (a.root+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset]
    simpa [addr] using ptr24
  have val24 : s28.regs.get .r8 = lane m (atIndex a i + 8) (a.root+8) := by
    rw [set24,read24,val20]
    <;> rfl
  obtain ⟨s31,eq28⟩ : ∃ b, b = step i28 s28 := ⟨_,rfl⟩
  obtain ⟨H31,set28,keep28⟩ := i28Write H28 eq28
  have val28 : s31.regs.get .r9 = (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) := by
    rw [set28,keep24 .r9 (by decide),keep20 .r9 (by decide),val17,val24]
    <;> rfl
  have tail := scan31 he ha i n lt next s31 H31
    (by rw [keep28 .rax (by decide),keep24 .rax (by decide),keep20 .rax (by decide),keep17 .rax (by decide),keep14 .rax (by decide),ix])
    (by rw [keep28 .rdi (by decide),keep24 .rdi (by decide),keep20 .rdi (by decide),keep17 .rdi (by decide),keep14 .rdi (by decide),row])
    (by rw [keep28 .r11 (by decide),keep24 .r11 (by decide),keep20 .r11 (by decide),keep17 .r11 (by decide),keep14 .r11 (by decide),out])
    acc (by rw [keep28 .r10 (by decide),keep24 .r10 (by decide),keep20 .r10 (by decide),keep17 .r10 (by decide),keep14 .r10 (by decide),bits])
    (by rw [val28])
  have run28 := prepend ha H28 (loaded ha H28) (op := i28) rfl (by decide) eq28 rfl rfl rfl (items := []) rfl tail
  have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by decide) eq24 rfl rfl rfl obs24 run28
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) rfl (by decide) eq20 rfl rfl rfl obs20 run24
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by decide) eq17 rfl rfl rfl obs17 run20
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by decide) eq14 rfl rfl rfl obs14 run17
  exact run14

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s h ix row out acc bits
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_left (by omega : a.count ≤ i)] at T
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (conclude he ha t T (by rw [regs,out]) acc (by rw [regs,bits]))
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  | succ n ih =>
    intro s h ix row out acc bits
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at T
    have rest := scan14 he ha i n (by omega) (ih (i+1) (by omega)) t T (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,out]) acc (by rw [regs,bits])
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
    rw [path,items]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,zeroStatus) :: (e.base+addr 5,i5) ::
      path e a 0 a.count

def accesses (e : Env) (_m : Memory) (a : Args) := items e a 0 a.count

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have idx : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  have row : s0.regs.get .rdi = addr (atIndex a 0) := by
    simp only [atIndex,Nat.zero_mul,Nat.add_zero]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have val0 : s3.regs.get .r11 = addr a.out := by
    rw [set0,idx]
    <;> rfl
  obtain ⟨s5,eq3⟩ : ∃ b, b = step zeroStatus s3 := ⟨_,rfl⟩
  obtain ⟨H5,set3,keep3⟩ := zeroStatusWrite H3 eq3
  have val3 : s5.regs.get .rax = 0 := by
    rw [set3]
    <;> rfl
  obtain ⟨s8,eq5⟩ : ∃ b, b = step i5 s5 := ⟨_,rfl⟩
  obtain ⟨H8,set5,keep5⟩ := i5Write H5 eq5
  have val5 : s8.regs.get .r10 = 0 := by
    rw [set5]
    <;> rfl
  have tail := loop he ha a.count 0 (Nat.zero_add _) s8 H8
    (by rw [keep5 .rax (by decide),val3];rfl)
    (by rw [keep5 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),row])
    (by rw [keep5 .r11 (by decide),keep3 .r11 (by decide),val0]) 0 val5
  rw [ref_eq he]
  have run5 := prepend ha H5 (loaded ha H5) (op := i5) rfl (by decide) eq5 rfl rfl rfl (items := []) rfl tail
  have run3 := prepend ha H3 (loaded ha H3) (op := zeroStatus) rfl (by decide) eq3 rfl rfl rfl (items := []) rfl run5
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) eq0 rfl rfl rfl (items := []) rfl run3
  exact run0

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args) (_he : Entry m a)
    (k d : Nat) (fit : d+k ≤ a.count) (x : DataAccess) (h : x ∈ items e a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      (∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩) ∨
      ∃ j, j+8 ≤ 32 ∧ x = ⟨false,addr (a.root+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  induction k generalizing d with
  | zero =>
    simp only [items,List.mem_cons] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8,by decide,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,h⟩)))
    · exact (exit h).imp_right Or.inl
  | succ k ih =>
    simp only [items,List.mem_cons] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8,by decide,h⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨d*a.stride+0,by unfold Args.stride;omega,?_⟩))
      simpa [atIndex,Nat.add_assoc] using h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨d*a.stride+8,by unfold Args.stride;omega,?_⟩))
      simpa [atIndex,Nat.add_assoc] using h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨d*a.stride+16,by unfold Args.stride;omega,?_⟩))
      simpa [atIndex,Nat.add_assoc] using h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨16,by decide,h⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨d*a.stride+24,by unfold Args.stride;omega,?_⟩))
      simpa [atIndex,Nat.add_assoc] using h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨24,by decide,h⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨d*a.stride+56,by unfold Args.stride;omega,?_⟩))
      simpa [atIndex,Nat.add_assoc] using h
    · refine Or.inr (Or.inr (Or.inl ⟨d*a.stride+32,by unfold Args.stride;omega,?_⟩))
      simpa [atIndex,Nat.add_assoc] using h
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


  rcases allowed e m a he a.count 0 (by omega) x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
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
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 16)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.rootFit (by omega : d+j < 32)))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (_m : Memory) (a : Args) (n i : Nat) :
    (path e a i n).length ≤ 28*n+13 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    simp only [path,List.length_cons]
    have := ih (i+1)
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (pathSize e m a a.count 0)))
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by rw [ref_eq he];exact answer_lt _ _ _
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


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ a d k = path e₂ a d k ∧ items e₁ a d k = items e₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      simp only [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1,same.1,same.2,and_self]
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeBlobsHeld.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x24000, 0x22000, 0x30000, 0⟩
  let mem : Mem := (mkCodeMem base imageBytes).writeSize .q (addr args.query) 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.root)).set .rdx (addr args.query)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 16 p ∨ Within 0x24000 32 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeBlobsHeld
