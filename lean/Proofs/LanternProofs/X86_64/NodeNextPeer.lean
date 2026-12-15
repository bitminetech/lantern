import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.NodeNextPeer
import LanternModels.X86_64.lantern_node_next_peerImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeNextPeer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeNextPeer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_next_peer.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 22*a.count+14



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
private def i6 : Instr := ⟨.jcc .e (94), 2⟩
private def i8 : Instr := ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩
private def i11 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i15 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i17 : Instr := ⟨.muldiv .div .q (.reg .r8), 3⟩
private def i20 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
private def i23 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩
private def i26 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
private def i29 : Instr := ⟨.imulr .q .r9 (.reg .rax) (some 240), 7⟩
private def i36 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i39 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 16 }), 4⟩
private def i43 : Instr := ⟨.bin .and .q (.reg .r10) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def i47 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def i51 : Instr := ⟨.jcc .ne (30), 2⟩
private def i53 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 24 }), 4⟩
private def i57 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 24 }), 4⟩
private def i61 : Instr := ⟨.jcc .ne (20), 2⟩
private def i63 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 104 }), 4⟩
private def i67 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 32 }), 4⟩
private def i71 : Instr := ⟨.jcc .b (10), 2⟩
private def i73 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 112 }), 4⟩
private def i77 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 40 }), 4⟩
private def i81 : Instr := ⟨.jcc .be (26), 2⟩
private def i83 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm (1)), 4⟩
private def i87 : Instr := ⟨.jcc .e (13), 2⟩
private def i89 : Instr := ⟨.bin .add .q (.reg .rax) (.imm (1)), 4⟩
private def i93 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private def i96 : Instr := ⟨.jcc .b (-69), 2⟩
private def i100 : Instr := ⟨.jmp (.rel (-73)), 2⟩
private def i102 : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x06]),
   (3, i3, [0x4d, 0x85, 0xc0]),
   (6, i6, [0x74, 0x5e]),
   (8, i8, [0x49, 0x89, 0xd3]),
   (11, i11, [0x48, 0x8b, 0x46, 0x08]),
   (15, i15, [0x31, 0xd2]),
   (17, i17, [0x49, 0xf7, 0xf0]),
   (20, i20, [0x48, 0x89, 0xd0]),
   (23, i23, [0x4c, 0x89, 0xda]),
   (26, i26, [0x4c, 0x89, 0xc1]),
   (29, i29, [0x4c, 0x69, 0xc8, 0xf0, 0x00, 0x00, 0x00]),
   (36, i36, [0x49, 0x01, 0xf9]),
   (39, i39, [0x4d, 0x8b, 0x51, 0x10]),
   (43, i43, [0x4c, 0x23, 0x56, 0x10]),
   (47, i47, [0x4c, 0x3b, 0x56, 0x10]),
   (51, i51, [0x75, 0x1e]),
   (53, i53, [0x4d, 0x8b, 0x51, 0x18]),
   (57, i57, [0x4c, 0x3b, 0x56, 0x18]),
   (61, i61, [0x75, 0x14]),
   (63, i63, [0x4d, 0x8b, 0x51, 0x68]),
   (67, i67, [0x4c, 0x3b, 0x56, 0x20]),
   (71, i71, [0x72, 0x0a]),
   (73, i73, [0x4d, 0x8b, 0x51, 0x70]),
   (77, i77, [0x4c, 0x3b, 0x56, 0x28]),
   (81, i81, [0x76, 0x1a]),
   (83, i83, [0x48, 0x83, 0xe9, 0x01]),
   (87, i87, [0x74, 0x0d]),
   (89, i89, [0x48, 0x83, 0xc0, 0x01]),
   (93, i93, [0x4c, 0x39, 0xc0]),
   (96, i96, [0x72, 0xbb]),
   (98, zeroStatus, [0x31, 0xc0]),
   (100, i100, [0xeb, 0xb7]),
   (102, i102, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (109, publish, [0x48, 0x89, 0x02]),
   (112, zeroStatus, [0x31, 0xc0]),
   (114, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 115 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
    (fits : i + op.len ≤ 115) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 115)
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
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s =
      (s.setReg .q .r11 (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s =
      (s.setReg .q .rax ((s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i15Step {s : Cpu} (h : s.ms = none) :
    X86.step i15 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s =
      (s.setReg .q .rax (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      (s.setReg .q .rdx (s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s =
      (s.setReg .q .rcx (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i43Step {s : Cpu} (h : s.ms = none) :
    X86.step i43 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& (s.mem.readSize .q (s.regs.get .rsi + addr 16))) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 &&& (s.mem.readSize .q (s.regs.get .rsi + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i53Step {s : Cpu} (h : s.ms = none) :
    X86.step i53 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i63Step {s : Cpu} (h : s.ms = none) :
    X86.step i63 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 104)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 112)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1#64) s.flags)).setReg .q .rcx (s.regs.get .rcx - 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax (s.regs.get .rax + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem zeroStatusStep {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i102Step {s : Cpu} (h : s.ms = none) :
    X86.step i102 s =
      (s.setReg .q .rax ((-1#64))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem step_div_r8 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hr8 : s.regs.get .r8 ≠ 0#64) :
    let d := s.regs.get .r8
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hcnz : (s.regs.get .r8).toNat ≠ 0 := by
    intro h0; apply hr8; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .r8)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .r8).toNat)) := by
    rw [hhi]
    change Value.divPairU .q 0#64 (s.getReg .q .rax) (s.getReg .q .r8) = _
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .r8).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i17 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .r8)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rdx .rax (by decide)]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]


open Lantern.Proofs.X86_64.lantern_trie_hp
  (byCount byCountR dynamicRStep dynamicStep readCount readCountR shifted shrStep)

private theorem testStep {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 32)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 40)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r8 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,testStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rdx) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i11Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = ((s.mem.readSize .q (s.regs.get .rsi + addr 8))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i15Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i15Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rdx) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .r11) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .r8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 16))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i39Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i43Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 &&& (s.mem.readSize .q (s.regs.get .rsi + addr 16))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i43Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧ b.regs = s.regs := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
  simp [cc_eq]

private theorem i53Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i53 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 24))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i53Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i57Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧ b.regs = s.regs := by
  rw [hb,i57Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
  simp [cc_eq]

private theorem i63Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 104))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+4) mem ∧ Cc.eval .b b.flags = decide ((s.regs.get .r10).toNat < (s.mem.readSize .q (s.regs.get .rsi + addr 32)).toNat) ∧ b.regs = s.regs := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow ..

private theorem i73Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 112))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i73Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i77Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+4) mem ∧ Cc.eval .be b.flags = decide ((s.regs.get .r10).toNat ≤ (s.mem.readSize .q (s.regs.get .rsi + addr 40)).toNat) ∧ b.regs = s.regs := by
  rw [hb,i77Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (Cc.b.eval (Flags.sub .q _ _ _) || Cc.e.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow,cc_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.lt_def, ← BitVec.toNat_inj]
  omega

private theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 1#64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i83Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i89Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ Cc.eval .b b.flags = decide ((s.regs.get .rax).toNat < (s.regs.get .r8).toNat) ∧ b.regs = s.regs := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow ..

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

private theorem i102Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+7) mem ∧ b.regs.get .rax = ((-1#64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i102Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (outArg : s.regs.get .rdx = addr a.out) (val : s.regs.get .rax = addr v) :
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
  [(e.base+109,publish),(e.base+112,zeroStatus),(e.base+114,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 109 e.cpu.mem)
    (out : b.regs.get .rdx = addr a.out) (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 109 v b c B hc out val
  obtain ⟨D,z,_⟩ := zeroStatusWrite C hd
  have last := done he ha v 114 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem jump6 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 6 e.cpu.mem) (ht : t = step i6 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 102 else 8) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 8 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (94) = e.base + addr 102 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (94)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨102,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 102 else e.base+addr 8} := by
    rw [ht,i6,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump51 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 51 e.cpu.mem) (ht : t = step i51 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 83 else 53) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 53 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (30) = e.base + addr 83 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (30)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨83,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 83 else e.base+addr 53} := by
    rw [ht,i51,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump61 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 61 e.cpu.mem) (ht : t = step i61 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 83 else 63) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 63 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 83 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨83,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 83 else e.base+addr 63} := by
    rw [ht,i61,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump71 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 71 e.cpu.mem) (ht : t = step i71 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 83 else 73) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 73 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (10) = e.base + addr 83 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (10)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨83,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 83 else e.base+addr 73} := by
    rw [ht,i71,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump81 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 81 e.cpu.mem) (ht : t = step i81 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 109 else 83) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 83 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (26) = e.base + addr 109 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (26)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨109,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 109 else e.base+addr 83} := by
    rw [ht,i81,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump87 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 87 e.cpu.mem) (ht : t = step i87 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 102 else 89) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 89 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (13) = e.base + addr 102 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨102,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 102 else e.base+addr 89} := by
    rw [ht,i87,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump96 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 96 e.cpu.mem) (ht : t = step i96 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 29 else 98) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 98 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-69) = e.base + addr 29 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-69)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨29,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 29 else e.base+addr 98} := by
    rw [ht,i96,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump100 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 100 e.cpu.mem) (ht : t = step i100 s) :
    At e t 29 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-73) = e.base + addr 29 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-73)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨29,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i100,step_jmp_rel (-73) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem tablePtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdi = addr a.table :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 0 (by simp [argsList]))

private theorem queryPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 1 (by simp [argsList]))

private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = s.regs.get .rax * 240 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i29,step_imulr .q .r9 _ (some 240) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def pathAdvance (e : Env) (a : Args) (i n : Nat) (tail : Log) :=
  (e.base+addr 83,i83) :: (e.base+addr 87,i87) :: (if n = 0 then (e.base+addr 102,i102) :: endLog e else
    (e.base+addr 89,i89) :: (e.base+addr 93,i93) :: (e.base+addr 96,i96) ::
      (if i+1 < a.count then tail else (e.base+addr 98,zeroStatus) :: (e.base+addr 100,i100) :: tail))

def pathTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 73,i73) :: (e.base+addr 77,i77) :: (e.base+addr 81,i81) ::
      (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then endLog e else tail)

def pathTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 63,i63) :: (e.base+addr 67,i67) :: (e.base+addr 71,i71) ::
      (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) then pathTest3 e m a i tail else tail)

def pathTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 53,i53) :: (e.base+addr 57,i57) :: (e.base+addr 61,i61) ::
      (if u64At m (atIndex a i+24) = u64At m (a.query+24) then pathTest2 e m a i tail else tail)

def pathTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 29,i29) :: (e.base+addr 36,i36) :: (e.base+addr 39,i39) ::
      (e.base+addr 43,i43) :: (e.base+addr 47,i47) :: (e.base+addr 51,i51) ::
      (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) then pathTest1 e m a i tail else tail)

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+addr 102,i102) :: endLog e
  | i, n+1 => pathTest0 e m a i (pathAdvance e a i n (path e m a ((i+1)%a.count) n))

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 6,i6) ::
      (if a.count = 0 then (e.base+addr 102,i102) :: endLog e else
    (e.base+addr 8,i8) :: (e.base+addr 11,i11) :: (e.base+addr 15,i15) ::
      (e.base+addr 17,i17) :: (e.base+addr 20,i20) :: (e.base+addr 23,i23) ::
      (e.base+addr 26,i26) :: path e m a (start m a) a.count)


def itemsAdvance (e : Env) (a : Args) (i n : Nat) (tail : List DataAccess) :=
  (if n = 0 then exitData e a else
    (if i+1 < a.count then tail else tail))

def itemsTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (atIndex a i+112),8⟩ :: ⟨false,addr (a.query+40),8⟩ :: (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then exitData e a else tail)

def itemsTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (atIndex a i+104),8⟩ :: ⟨false,addr (a.query+32),8⟩ :: (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) then itemsTest3 e m a i tail else tail)

def itemsTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (atIndex a i+24),8⟩ :: ⟨false,addr (a.query+24),8⟩ :: (if u64At m (atIndex a i+24) = u64At m (a.query+24) then itemsTest2 e m a i tail else tail)

def itemsTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (atIndex a i+16),8⟩ :: ⟨false,addr (a.query+16),8⟩ :: ⟨false,addr (a.query+16),8⟩ ::
      (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) then itemsTest1 e m a i tail else tail)

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => exitData e a
  | i, n+1 => itemsTest0 e m a i (itemsAdvance e a i n (items e m a ((i+1)%a.count) n))

def accesses (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ⟨false,addr (a.query+0),8⟩ :: (if a.count = 0 then exitData e a else
    ⟨false,addr (a.query+8),8⟩ :: items e m a (start m a) a.count)

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s102 : Cpu) (H102 : At e s102 102 e.cpu.mem) (out : s102.regs.get .rdx = addr a.out) :
    Runs e a s102 missing ((e.base+addr 102,i102) :: endLog e) (exitData e a) := by
  obtain ⟨s109,eq102⟩ : ∃ b, b = step i102 s102 := ⟨_,rfl⟩
  obtain ⟨H109,set102,keep102⟩ := i102Write H102 eq102
  have val102 : s109.regs.get .rax = addr missing := by
    rw [set102]
    <;> rfl
  have tail := finish he ha s109 H109 (by rw [keep102 .rdx (by decide),out]) missing val102
  have run102 := prepend ha H102 (loaded ha H102) (op := i102) rfl (by decide) eq102 rfl rfl rfl (items := []) rfl tail
  exact run102


private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 29 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rcx = addr (n+1) →
    s.regs.get .rdx = addr a.out → s.regs.get .r8 = addr a.count →
    Runs e a s (search m a i (n+1)) (path e m a i (n+1)) (items e m a i (n+1))

private theorem inspect3 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count)
    (reject : ∀ t, At e t 83 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .rdx = addr a.out → t.regs.get .r8 = addr a.count → Runs e a t v log data)
    (s73 : Cpu) (H73 : At e s73 73 e.cpu.mem)
    (ix : s73.regs.get .rax = addr i) (left : s73.regs.get .rcx = addr (n+1))
    (out : s73.regs.get .rdx = addr a.out) (cnt : s73.regs.get .r8 = addr a.count)
    (row : s73.regs.get .r9 = addr (atIndex a i)) :
    Runs e a s73 (if u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v)
      (pathTest3 e m a i log) (itemsTest3 e m a i data) := by
  obtain ⟨s77,eq73⟩ : ∃ b, b = step i73 s73 := ⟨_,rfl⟩
  obtain ⟨H77,set73,keep73⟩ := i73Write H73 eq73
  have ptr73 : s73.regs.get .r9 + addr 112 = addr (atIndex a i+112) := by
    rw [row,← BitVec.ofNat_add]
  have read73 : s73.mem.readSize .q (s73.regs.get .r9 + addr 112) = addr (u64At m (atIndex a i+112)) := by
    rw [ptr73,H73.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+112) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt lt;omega)
  have obs73 : accessOf i73 s73 = [⟨false,addr (atIndex a i+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset]
    simpa [addr] using ptr73
  have val73 : s77.regs.get .r10 = addr (u64At m (atIndex a i+112)) := by
    rw [set73,read73]
    <;> rfl
  obtain ⟨s81,eq77⟩ : ∃ b, b = step i77 s77 := ⟨_,rfl⟩
  obtain ⟨H81,set77,regs77⟩ := i77Write H77 eq77
  have ptr77 : s77.regs.get .rsi + addr 40 = addr (a.query+40) := by
    rw [queryPtr ha H77,← BitVec.ofNat_add]
  have read77 : s77.mem.readSize .q (s77.regs.get .rsi + addr 40) = addr (u64At m (a.query+40)) := by
    rw [ptr77,H77.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+40) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs77 : accessOf i77 s77 = [⟨false,addr (a.query+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset]
    simpa [addr] using ptr77
  obtain ⟨s83,eq81⟩ : ∃ b, b = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H83,regs81⟩ := jump81 ha H81 eq81 (u64At m (atIndex a i+112) ≤ u64At m (a.query+40)) (by
    rw [set77,val73,read77]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,word])
  unfold pathTest3 itemsTest3
  by_cases ok : u64At m (atIndex a i+112) ≤ u64At m (a.query+40)
  · rw [ite_eq_left ok] at H83
    simp only [ok,true_and, ite_true]
    have tail := finish he ha _ H83 (by rw [regs81,regs77,keep73 .rdx (by decide),out]) i (by rw [regs81,regs77,keep73 .rax (by decide),ix])
    have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by decide) eq81 rfl rfl rfl (items := []) rfl tail
    have run77 := prepend ha H77 (loaded ha H77) (op := i77) rfl (by decide) eq77 rfl rfl rfl obs77 run81
    have run73 := prepend ha H73 (loaded ha H73) (op := i73) rfl (by decide) eq73 rfl rfl rfl obs73 run77
    exact run73

  · rw [ite_eq_right ok] at H83
    simp only [ok,false_and, ite_false]
    have tail := reject _ H83
      (by rw [regs81,regs77,keep73 .rax (by decide),ix])
      (by rw [regs81,regs77,keep73 .rcx (by decide),left])
      (by rw [regs81,regs77,keep73 .rdx (by decide),out])
      (by rw [regs81,regs77,keep73 .r8 (by decide),cnt])
    have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by decide) eq81 rfl rfl rfl (items := []) rfl tail
    have run77 := prepend ha H77 (loaded ha H77) (op := i77) rfl (by decide) eq77 rfl rfl rfl obs77 run81
    have run73 := prepend ha H73 (loaded ha H73) (op := i73) rfl (by decide) eq73 rfl rfl rfl obs73 run77
    exact run73

private theorem inspect2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count)
    (reject : ∀ t, At e t 83 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .rdx = addr a.out → t.regs.get .r8 = addr a.count → Runs e a t v log data)
    (s63 : Cpu) (H63 : At e s63 63 e.cpu.mem)
    (ix : s63.regs.get .rax = addr i) (left : s63.regs.get .rcx = addr (n+1))
    (out : s63.regs.get .rdx = addr a.out) (cnt : s63.regs.get .r8 = addr a.count)
    (row : s63.regs.get .r9 = addr (atIndex a i)) :
    Runs e a s63 (if u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v)
      (pathTest2 e m a i log) (itemsTest2 e m a i data) := by
  obtain ⟨s67,eq63⟩ : ∃ b, b = step i63 s63 := ⟨_,rfl⟩
  obtain ⟨H67,set63,keep63⟩ := i63Write H63 eq63
  have ptr63 : s63.regs.get .r9 + addr 104 = addr (atIndex a i+104) := by
    rw [row,← BitVec.ofNat_add]
  have read63 : s63.mem.readSize .q (s63.regs.get .r9 + addr 104) = addr (u64At m (atIndex a i+104)) := by
    rw [ptr63,H63.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+104) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt lt;omega)
  have obs63 : accessOf i63 s63 = [⟨false,addr (atIndex a i+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i63,Ea.addr,Ea.offset]
    simpa [addr] using ptr63
  have val63 : s67.regs.get .r10 = addr (u64At m (atIndex a i+104)) := by
    rw [set63,read63]
    <;> rfl
  obtain ⟨s71,eq67⟩ : ∃ b, b = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H71,set67,regs67⟩ := i67Write H67 eq67
  have ptr67 : s67.regs.get .rsi + addr 32 = addr (a.query+32) := by
    rw [queryPtr ha H67,← BitVec.ofNat_add]
  have read67 : s67.mem.readSize .q (s67.regs.get .rsi + addr 32) = addr (u64At m (a.query+32)) := by
    rw [ptr67,H67.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+32) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs67 : accessOf i67 s67 = [⟨false,addr (a.query+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset]
    simpa [addr] using ptr67
  obtain ⟨s73,eq71⟩ : ∃ b, b = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H73,regs71⟩ := jump71 ha H71 eq71 (¬(u64At m (a.query+32) ≤ u64At m (atIndex a i+104))) (by
    rw [set67,val63,read67]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,word, Nat.not_le])
  unfold pathTest2 itemsTest2
  by_cases ok : u64At m (a.query+32) ≤ u64At m (atIndex a i+104)
  · rw [ite_eq_right (fun h => h ok)] at H73
    simp only [ok,true_and, ite_true]
    have tail := inspect3 he ha i n v log data lt reject _ H73
      (by rw [regs71,regs67,keep63 .rax (by decide),ix])
      (by rw [regs71,regs67,keep63 .rcx (by decide),left])
      (by rw [regs71,regs67,keep63 .rdx (by decide),out])
      (by rw [regs71,regs67,keep63 .r8 (by decide),cnt])
      (by rw [regs71,regs67,keep63 .r9 (by decide),row])
    have run71 := prepend ha H71 (loaded ha H71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl tail
    have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by decide) eq67 rfl rfl rfl obs67 run71
    have run63 := prepend ha H63 (loaded ha H63) (op := i63) rfl (by decide) eq63 rfl rfl rfl obs63 run67
    exact run63

  · rw [ite_eq_left ok] at H73
    simp only [ok,false_and, ite_false]
    have tail := reject _ H73
      (by rw [regs71,regs67,keep63 .rax (by decide),ix])
      (by rw [regs71,regs67,keep63 .rcx (by decide),left])
      (by rw [regs71,regs67,keep63 .rdx (by decide),out])
      (by rw [regs71,regs67,keep63 .r8 (by decide),cnt])
    have run71 := prepend ha H71 (loaded ha H71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl tail
    have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by decide) eq67 rfl rfl rfl obs67 run71
    have run63 := prepend ha H63 (loaded ha H63) (op := i63) rfl (by decide) eq63 rfl rfl rfl obs63 run67
    exact run63

private theorem inspect1 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count)
    (reject : ∀ t, At e t 83 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .rdx = addr a.out → t.regs.get .r8 = addr a.count → Runs e a t v log data)
    (s53 : Cpu) (H53 : At e s53 53 e.cpu.mem)
    (ix : s53.regs.get .rax = addr i) (left : s53.regs.get .rcx = addr (n+1))
    (out : s53.regs.get .rdx = addr a.out) (cnt : s53.regs.get .r8 = addr a.count)
    (row : s53.regs.get .r9 = addr (atIndex a i)) :
    Runs e a s53 (if u64At m (atIndex a i+24) = u64At m (a.query+24) ∧ u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v)
      (pathTest1 e m a i log) (itemsTest1 e m a i data) := by
  obtain ⟨s57,eq53⟩ : ∃ b, b = step i53 s53 := ⟨_,rfl⟩
  obtain ⟨H57,set53,keep53⟩ := i53Write H53 eq53
  have ptr53 : s53.regs.get .r9 + addr 24 = addr (atIndex a i+24) := by
    rw [row,← BitVec.ofNat_add]
  have read53 : s53.mem.readSize .q (s53.regs.get .r9 + addr 24) = addr (u64At m (atIndex a i+24)) := by
    rw [ptr53,H53.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+24) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt lt;omega)
  have obs53 : accessOf i53 s53 = [⟨false,addr (atIndex a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i53,Ea.addr,Ea.offset]
    simpa [addr] using ptr53
  have val53 : s57.regs.get .r10 = addr (u64At m (atIndex a i+24)) := by
    rw [set53,read53]
    <;> rfl
  obtain ⟨s61,eq57⟩ : ∃ b, b = step i57 s57 := ⟨_,rfl⟩
  obtain ⟨H61,set57,regs57⟩ := i57Write H57 eq57
  have ptr57 : s57.regs.get .rsi + addr 24 = addr (a.query+24) := by
    rw [queryPtr ha H57,← BitVec.ofNat_add]
  have read57 : s57.mem.readSize .q (s57.regs.get .rsi + addr 24) = addr (u64At m (a.query+24)) := by
    rw [ptr57,H57.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+24) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs57 : accessOf i57 s57 = [⟨false,addr (a.query+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset]
    simpa [addr] using ptr57
  obtain ⟨s63,eq61⟩ : ∃ b, b = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H63,regs61⟩ := jump61 ha H61 eq61 (¬(u64At m (atIndex a i+24) = u64At m (a.query+24))) (by
    rw [set57,val53,read57]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,word])
  unfold pathTest1 itemsTest1
  by_cases ok : u64At m (atIndex a i+24) = u64At m (a.query+24)
  · rw [ite_eq_right (fun h => h ok)] at H63
    simp only [ok,true_and, ite_true]
    have tail := inspect2 he ha i n v log data lt reject _ H63
      (by rw [regs61,regs57,keep53 .rax (by decide),ix])
      (by rw [regs61,regs57,keep53 .rcx (by decide),left])
      (by rw [regs61,regs57,keep53 .rdx (by decide),out])
      (by rw [regs61,regs57,keep53 .r8 (by decide),cnt])
      (by rw [regs61,regs57,keep53 .r9 (by decide),row])
    have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by decide) eq61 rfl rfl rfl (items := []) rfl tail
    have run57 := prepend ha H57 (loaded ha H57) (op := i57) rfl (by decide) eq57 rfl rfl rfl obs57 run61
    have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by decide) eq53 rfl rfl rfl obs53 run57
    exact run53

  · rw [ite_eq_left ok] at H63
    simp only [ok,false_and, ite_false]
    have tail := reject _ H63
      (by rw [regs61,regs57,keep53 .rax (by decide),ix])
      (by rw [regs61,regs57,keep53 .rcx (by decide),left])
      (by rw [regs61,regs57,keep53 .rdx (by decide),out])
      (by rw [regs61,regs57,keep53 .r8 (by decide),cnt])
    have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by decide) eq61 rfl rfl rfl (items := []) rfl tail
    have run57 := prepend ha H57 (loaded ha H57) (op := i57) rfl (by decide) eq57 rfl rfl rfl obs57 run61
    have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by decide) eq53 rfl rfl rfl obs53 run57
    exact run53

private theorem inspect0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count)
    (reject : ∀ t, At e t 83 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .rdx = addr a.out → t.regs.get .r8 = addr a.count → Runs e a t v log data)
    (s29 : Cpu) (H29 : At e s29 29 e.cpu.mem)
    (ix : s29.regs.get .rax = addr i) (left : s29.regs.get .rcx = addr (n+1))
    (out : s29.regs.get .rdx = addr a.out) (cnt : s29.regs.get .r8 = addr a.count) :
    Runs e a s29 (if (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16) ∧ u64At m (atIndex a i+24) = u64At m (a.query+24) ∧ u64At m (a.query+32) ≤ u64At m (atIndex a i+104) ∧ u64At m (atIndex a i+112) ≤ u64At m (a.query+40) then i else v)
      (pathTest0 e m a i log) (itemsTest0 e m a i data) := by
  obtain ⟨s36,eq29⟩ : ∃ b, b = step i29 s29 := ⟨_,rfl⟩
  obtain ⟨H36,set29,keep29⟩ := i29Write H29 eq29
  have val29 : s36.regs.get .r9 = addr (i*240) := by
    rw [set29]
    rw [ix]; exact (BitVec.ofNat_mul ..).symm
    <;> rfl
  obtain ⟨s39,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H39,set36,keep36⟩ := i36Write H36 eq36
  have val36 : s39.regs.get .r9 = addr (atIndex a i) := by
    rw [set36,val29]
    rw [tablePtr ha H36,atIndex,BitVec.add_comm,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s43,eq39⟩ : ∃ b, b = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H43,set39,keep39⟩ := i39Write H39 eq39
  have ptr39 : s39.regs.get .r9 + addr 16 = addr (atIndex a i+16) := by
    rw [val36,← BitVec.ofNat_add]
  have read39 : s39.mem.readSize .q (s39.regs.get .r9 + addr 16) = addr (u64At m (atIndex a i+16)) := by
    rw [ptr39,H39.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+16) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;have := fitAt lt;omega)
  have obs39 : accessOf i39 s39 = [⟨false,addr (atIndex a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i39,Ea.addr,Ea.offset]
    simpa [addr] using ptr39
  have val39 : s43.regs.get .r10 = addr (u64At m (atIndex a i+16)) := by
    rw [set39,read39]
    <;> rfl
  obtain ⟨s47,eq43⟩ : ∃ b, b = step i43 s43 := ⟨_,rfl⟩
  obtain ⟨H47,set43,keep43⟩ := i43Write H43 eq43
  have ptr43 : s43.regs.get .rsi + addr 16 = addr (a.query+16) := by
    rw [queryPtr ha H43,← BitVec.ofNat_add]
  have read43 : s43.mem.readSize .q (s43.regs.get .rsi + addr 16) = addr (u64At m (a.query+16)) := by
    rw [ptr43,H43.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+16) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs43 : accessOf i43 s43 = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i43,Ea.addr,Ea.offset]
    simpa [addr] using ptr43
  have val43 : s47.regs.get .r10 = addr (u64At m (atIndex a i+16)) &&& addr (u64At m (a.query+16)) := by
    rw [set43,read43,val39]
    <;> rfl
  obtain ⟨s51,eq47⟩ : ∃ b, b = step i47 s47 := ⟨_,rfl⟩
  obtain ⟨H51,set47,regs47⟩ := i47Write H47 eq47
  have ptr47 : s47.regs.get .rsi + addr 16 = addr (a.query+16) := by
    rw [queryPtr ha H47,← BitVec.ofNat_add]
  have read47 : s47.mem.readSize .q (s47.regs.get .rsi + addr 16) = addr (u64At m (a.query+16)) := by
    rw [ptr47,H47.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+16) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs47 : accessOf i47 s47 = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i47,Ea.addr,Ea.offset]
    simpa [addr] using ptr47
  obtain ⟨s53,eq51⟩ : ∃ b, b = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H53,regs51⟩ := jump51 ha H51 eq51 (¬((u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16))) (by
    rw [set47,val43,read47]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,mask])
  unfold pathTest0 itemsTest0
  by_cases ok : (u64At m (atIndex a i+16) &&& u64At m (a.query+16)) = u64At m (a.query+16)
  · rw [ite_eq_right (fun h => h ok)] at H53
    simp only [ok,true_and, ite_true]
    have tail := inspect1 he ha i n v log data lt reject _ H53
      (by rw [regs51,regs47,keep43 .rax (by decide),keep39 .rax (by decide),keep36 .rax (by decide),keep29 .rax (by decide),ix])
      (by rw [regs51,regs47,keep43 .rcx (by decide),keep39 .rcx (by decide),keep36 .rcx (by decide),keep29 .rcx (by decide),left])
      (by rw [regs51,regs47,keep43 .rdx (by decide),keep39 .rdx (by decide),keep36 .rdx (by decide),keep29 .rdx (by decide),out])
      (by rw [regs51,regs47,keep43 .r8 (by decide),keep39 .r8 (by decide),keep36 .r8 (by decide),keep29 .r8 (by decide),cnt])
      (by rw [regs51,regs47,keep43 .r9 (by decide),keep39 .r9 (by decide),val36])
    have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by decide) eq51 rfl rfl rfl (items := []) rfl tail
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by decide) eq47 rfl rfl rfl obs47 run51
    have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by decide) eq43 rfl rfl rfl obs43 run47
    have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by decide) eq39 rfl rfl rfl obs39 run43
    have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by decide) eq36 rfl rfl rfl (items := []) rfl run39
    have run29 := prepend ha H29 (loaded ha H29) (op := i29) rfl (by decide) eq29 rfl rfl rfl (items := []) rfl run36
    exact run29

  · rw [ite_eq_left ok] at H53
    simp only [ok,false_and, ite_false]
    have tail := reject _ H53
      (by rw [regs51,regs47,keep43 .rax (by decide),keep39 .rax (by decide),keep36 .rax (by decide),keep29 .rax (by decide),ix])
      (by rw [regs51,regs47,keep43 .rcx (by decide),keep39 .rcx (by decide),keep36 .rcx (by decide),keep29 .rcx (by decide),left])
      (by rw [regs51,regs47,keep43 .rdx (by decide),keep39 .rdx (by decide),keep36 .rdx (by decide),keep29 .rdx (by decide),out])
      (by rw [regs51,regs47,keep43 .r8 (by decide),keep39 .r8 (by decide),keep36 .r8 (by decide),keep29 .r8 (by decide),cnt])
    have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by decide) eq51 rfl rfl rfl (items := []) rfl tail
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by decide) eq47 rfl rfl rfl obs47 run51
    have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by decide) eq43 rfl rfl rfl obs43 run47
    have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by decide) eq39 rfl rfl rfl obs39 run43
    have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by decide) eq36 rfl rfl rfl (items := []) rfl run39
    have run29 := prepend ha H29 (loaded ha H29) (op := i29) rfl (by decide) eq29 rfl rfl rfl (items := []) rfl run36
    exact run29

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j)
    (s83 : Cpu) (H83 : At e s83 83 e.cpu.mem)
    (ix : s83.regs.get .rax = addr i) (left : s83.regs.get .rcx = addr (n+1))
    (out : s83.regs.get .rdx = addr a.out) (cnt : s83.regs.get .r8 = addr a.count) :
    Runs e a s83 (search m a ((i+1)%a.count) n)
      (pathAdvance e a i n (path e m a ((i+1)%a.count) n))
      (itemsAdvance e a i n (items e m a ((i+1)%a.count) n)) := by
  have cap := countBound he
  have small : (addr n).toNat = n := Nat.mod_eq_of_lt (by omega)
  obtain ⟨s87,eq83⟩ : ∃ b, b = step i83 s83 := ⟨_,rfl⟩
  obtain ⟨H87,set83,keep83⟩ := i83Write H83 eq83
  have val83 : s87.regs.get .rcx = addr n := by
    rw [set83,left]
    rw [show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..]
    change addr n + 1#64 - 1#64 = addr n
    bv_omega
    <;> rfl
  obtain ⟨s89,eq87⟩ : ∃ b, b = step i87 s87 := ⟨_,rfl⟩
  obtain ⟨H89,regs87⟩ := jump87 ha H87 eq87 (n = 0) (by
    rw [eq83,i83Step H83.live]
    change Cc.eval .e (Flags.sub .q (s83.regs.get .rcx) 1#64 s83.flags) = _
    rw [cc_eq,left]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← BitVec.toNat_inj,show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt (by omega)]
    change n+1 = 1 ↔ n = 0
    omega)
  unfold pathAdvance itemsAdvance
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at H89
    simp only [ite_eq_left hn,hn,empty,ite_true]
    have tail := miss he ha _ H89 (by rw [regs87,keep83 .rdx (by decide),out])
    have run87 := prepend ha H87 (loaded ha H87) (op := i87) rfl (by decide) eq87 rfl rfl rfl (items := []) rfl tail
    have run83 := prepend ha H83 (loaded ha H83) (op := i83) rfl (by decide) eq83 rfl rfl rfl (items := []) rfl run87
    exact run83

  rw [ite_eq_right hn] at H89
  simp only [ite_eq_right hn]
  have go : ∀ t, At e t 29 e.cpu.mem → t.regs.get .rax = addr ((i+1)%a.count) → t.regs.get .rcx = addr n →
      t.regs.get .rdx = addr a.out → t.regs.get .r8 = addr a.count →
      Runs e a t (search m a ((i+1)%a.count) n)
        (path e m a ((i+1)%a.count) n) (items e m a ((i+1)%a.count) n) := by
    cases n with
    | zero => contradiction
    | succ j => exact next j rfl
  obtain ⟨s93,eq89⟩ : ∃ b, b = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H93,set89,keep89⟩ := i89Write H89 eq89
  have val89 : s93.regs.get .rax = addr (i+1) := by
    rw [set89,regs87,keep83 .rax (by decide),ix]
    exact (BitVec.ofNat_add ..).symm
    <;> rfl
  obtain ⟨s96,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,regs93⟩ := i93Write H93 eq93
  obtain ⟨s98,eq96⟩ : ∃ b, b = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H98,regs96⟩ := jump96 ha H96 eq96 (i+1 < a.count) (by
    rw [set93,val89,keep89 .r8 (by decide),regs87,keep83 .r8 (by decide),cnt]
    rw [show (addr (i+1)).toNat = i+1 from Nat.mod_eq_of_lt (by omega),
      show (addr a.count).toNat = a.count from Nat.mod_eq_of_lt cap])
  by_cases yes : i+1 < a.count
  · rw [ite_eq_left yes] at H98
    simp only [ite_eq_left yes]
    have tail := go _ H98
      (by rw [regs96,regs93,val89,Nat.mod_eq_of_lt yes])
      (by rw [regs96,regs93,keep89 .rcx (by decide),regs87,val83])
      (by rw [regs96,regs93,keep89 .rdx (by decide),regs87,keep83 .rdx (by decide),out])
      (by rw [regs96,regs93,keep89 .r8 (by decide),regs87,keep83 .r8 (by decide),cnt])
    have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl tail
    have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
    have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by decide) eq89 rfl rfl rfl (items := []) rfl run93
    have run87 := prepend ha H87 (loaded ha H87) (op := i87) rfl (by decide) eq87 rfl rfl rfl (items := []) rfl run89
    have run83 := prepend ha H83 (loaded ha H83) (op := i83) rfl (by decide) eq83 rfl rfl rfl (items := []) rfl run87
    exact run83

  rw [ite_eq_right yes] at H98
  simp only [ite_eq_right yes]
  have wrap : (i+1)%a.count = 0 := by rw [show i+1 = a.count by omega,Nat.mod_self]
  obtain ⟨s100,eq98⟩ : ∃ b, b = step zeroStatus s98 := ⟨_,rfl⟩
  obtain ⟨H100,set98,keep98⟩ := zeroStatusWrite H98 eq98
  have val98 : s100.regs.get .rax = addr 0 := by
    rw [set98]
    <;> rfl
  obtain ⟨sNext,eq100⟩ : ∃ b, b = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨HNext,regs100⟩ := jump100 ha H100 eq100
  have tail := go _ HNext
    (by rw [regs100,val98,wrap])
    (by rw [regs100,keep98 .rcx (by decide),regs96,regs93,keep89 .rcx (by decide),regs87,val83])
    (by rw [regs100,keep98 .rdx (by decide),regs96,regs93,keep89 .rdx (by decide),regs87,keep83 .rdx (by decide),out])
    (by rw [regs100,keep98 .r8 (by decide),regs96,regs93,keep89 .r8 (by decide),regs87,keep83 .r8 (by decide),cnt])
  have run100 := prepend ha H100 (loaded ha H100) (op := i100) rfl (by decide) eq100 rfl rfl rfl (items := []) rfl tail
  have run98 := prepend ha H98 (loaded ha H98) (op := zeroStatus) rfl (by decide) eq98 rfl rfl rfl (items := []) rfl run100
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run98
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
  have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by decide) eq89 rfl rfl rfl (items := []) rfl run93
  have run87 := prepend ha H87 (loaded ha H87) (op := i87) rfl (by decide) eq87 rfl rfl rfl (items := []) rfl run89
  have run83 := prepend ha H83 (loaded ha H83) (op := i83) rfl (by decide) eq83 rfl rfl rfl (items := []) rfl run87
  exact run83

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (n i : Nat) (lt : i < a.count)
    (bound : n+1 ≤ a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s hs hi hl ho hc
    rw [more,path,items]
    exact inspect0 he ha i 0 _ _ _ lt (advance he ha i 0 lt bound (by intro j h;omega)) s hs hi hl ho hc
  | succ k ih =>
    intro s hs hi hl ho hc
    rw [more,path,items]
    refine inspect0 he ha i (k+1) _ _ _ lt ?_ s hs hi hl ho hc
    apply advance he ha i _ lt bound
    intro j hj
    cases hj
    exact ih _ (Nat.mod_lt _ (by omega)) (by omega)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have out : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have small : (addr a.count).toNat = a.count := Nat.mod_eq_of_lt (countBound he)
  have zero : addr a.count = 0#64 ↔ a.count = 0 := by rw [← BitVec.toNat_inj,small]; rfl
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have ptr0 : s0.regs.get .rsi + addr 0 = addr (a.query+0) := by
    rw [queryPtr ha H0,← BitVec.ofNat_add]
  have read0 : s0.mem.readSize .q (s0.regs.get .rsi + addr 0) = addr (u64At m (a.query+0)) := by
    rw [ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+0) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset]
    simpa [addr] using ptr0
  have val0 : s3.regs.get .r8 = addr a.count := by
    rw [set0,read0]
    rw [Nat.add_zero,he.countEq]
    <;> rfl
  obtain ⟨s6,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,set3,regs3⟩ := i3Write H3 eq3
  obtain ⟨s8,eq6⟩ : ∃ b, b = step i6 s6 := ⟨_,rfl⟩
  obtain ⟨H8,regs6⟩ := jump6 ha H6 eq6 (a.count = 0) (by
    rw [set3,val0];simp only [zero])
  rw [ref_eq,trace,accesses]
  by_cases hn : a.count = 0
  · rw [ite_eq_left hn] at H8
    simp only [hn,empty,ite_true]
    have tail := miss he ha _ H8 (by rw [regs6,regs3,keep0 .rdx (by decide),out])
    have run6 := prepend ha H6 (loaded ha H6) (op := i6) rfl (by decide) eq6 rfl rfl rfl (items := []) rfl tail
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by decide) eq3 rfl rfl rfl (items := []) rfl run6
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) eq0 rfl rfl rfl obs0 run3
    exact run0

  rw [ite_eq_right hn] at H8
  simp only [ite_eq_right hn]
  obtain ⟨s11,eq8⟩ : ∃ b, b = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,set8,keep8⟩ := i8Write H8 eq8
  have val8 : s11.regs.get .r11 = addr a.out := by
    rw [set8]
    rw [regs6,regs3,keep0 .rdx (by decide),out]
    <;> rfl
  obtain ⟨s15,eq11⟩ : ∃ b, b = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨H15,set11,keep11⟩ := i11Write H11 eq11
  have ptr11 : s11.regs.get .rsi + addr 8 = addr (a.query+8) := by
    rw [queryPtr ha H11,← BitVec.ofNat_add]
  have read11 : s11.mem.readSize .q (s11.regs.get .rsi + addr 8) = addr (u64At m (a.query+8)) := by
    rw [ptr11,H11.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+8) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs11 : accessOf i11 s11 = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset]
    simpa [addr] using ptr11
  have val11 : s15.regs.get .rax = addr (u64At m (a.query+8)) := by
    rw [set11,read11]
    <;> rfl
  obtain ⟨s17,eq15⟩ : ∃ b, b = step i15 s15 := ⟨_,rfl⟩
  obtain ⟨H17,set15,keep15⟩ := i15Write H15 eq15
  have val15 : s17.regs.get .rdx = 0 := by
    rw [set15]
    <;> rfl
  obtain ⟨s20,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
  have Hdiv := step_div_r8 s17 H17.live val15 (by rw [keep15 .r8 (by decide),keep11 .r8 (by decide),keep8 .r8 (by decide),regs6,regs3,val0]; exact mt zero.mp hn)
  dsimp only at Hdiv
  rw [← eq17] at Hdiv
  obtain ⟨hl,hm,hpc,hd,hf,rdx,keep17⟩ := Hdiv
  have H20 : At e s20 20 e.cpu.mem :=
    H17.same (len := 3) hl hpc hm (fun g ga _ gd _ _ _ _ => keep17 g ga gd) hd hf
  have rem : s20.regs.get .rdx = addr (start m a) := by
    rw [rdx,keep15 .rax (by decide),val11,keep15 .r8 (by decide),keep11 .r8 (by decide),keep8 .r8 (by decide),regs6,regs3,val0,word,small]
    rfl
  obtain ⟨s23,eq20⟩ : ∃ b, b = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H23,set20,keep20⟩ := i20Write H20 eq20
  have val20 : s23.regs.get .rax = addr (start m a) := by
    rw [set20]
    rw [rem]
    <;> rfl
  obtain ⟨s26,eq23⟩ : ∃ b, b = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,set23,keep23⟩ := i23Write H23 eq23
  have val23 : s26.regs.get .rdx = addr a.out := by
    rw [set23]
    rw [keep20 .r11 (by decide),keep17 .r11 (by decide) (by decide),keep15 .r11 (by decide),keep11 .r11 (by decide),val8]
    <;> rfl
  obtain ⟨s29,eq26⟩ : ∃ b, b = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H29,set26,keep26⟩ := i26Write H26 eq26
  have val26 : s29.regs.get .rcx = addr a.count := by
    rw [set26]
    rw [keep23 .r8 (by decide),keep20 .r8 (by decide),keep17 .r8 (by decide) (by decide),keep15 .r8 (by decide),keep11 .r8 (by decide),keep8 .r8 (by decide),regs6,regs3,val0]
    <;> rfl
  obtain ⟨j,hj⟩ : ∃ j, a.count = j+1 := ⟨a.count-1,by omega⟩
  rw [hj]
  have tail := loop he ha j (start m a) (Nat.mod_lt _ (by omega)) (by omega) _ H29
    (by rw [keep26 .rax (by decide),keep23 .rax (by decide),val20])
    (by rw [val26,hj])
    (by rw [keep26 .rdx (by decide),val23])
    (by rw [keep26 .r8 (by decide),keep23 .r8 (by decide),keep20 .r8 (by decide),keep17 .r8 (by decide) (by decide),keep15 .r8 (by decide),keep11 .r8 (by decide),keep8 .r8 (by decide),regs6,regs3,val0])
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl tail
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) rfl (by decide) eq20 rfl rfl rfl (items := []) rfl run23
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run20
  have run15 := prepend ha H15 (loaded ha H15) (op := i15) rfl (by decide) eq15 rfl rfl rfl (items := []) rfl run17
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by decide) eq11 rfl rfl rfl obs11 run15
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by decide) eq8 rfl rfl rfl (items := []) rfl run11
  have run6 := prepend ha H6 (loaded ha H6) (op := i6) rfl (by decide) eq6 rfl rfl rfl (items := []) rfl run8
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by decide) eq3 rfl rfl rfl (items := []) rfl run6
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) eq0 rfl rfl rfl obs0 run3
  exact run0

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)




private def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ a.count*240 ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      ∃ j, j+8 ≤ 48 ∧ x = ⟨false,addr (a.query+j),8⟩

private theorem allowed (e : Env) (m : Memory) (a : Args) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    simp [exitData] at hx
    exact hx.symm.imp_right Or.inl
  have query (d : Nat) (hd : d+8 ≤ 48) (hx : x = ⟨false,addr (a.query+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr ⟨d,hd,hx⟩))
  have scan (n i : Nat) (fit : 0 < n → i < a.count) (hx : x ∈ items e m a i n) : okAccess e a x := by
    induction n generalizing i with
    | zero => exact exit hx
    | succ n ih =>
      have lt := fit (by omega)
      have row (d : Nat) (hd : d+8 ≤ 120) (hx : x = ⟨false,addr (atIndex a i+d),8⟩) :
          okAccess e a x := by
        rw [atIndex,Nat.add_assoc] at hx
        exact Or.inr (Or.inr (Or.inl ⟨i*240+d,by omega,hx⟩))
      have fail (hx : x ∈ itemsAdvance e a i n (items e m a ((i+1)%a.count) n)) : okAccess e a x := by
        simp only [itemsAdvance,ite_self] at hx
        split at hx
        · exact exit hx
        · exact ih _ (fun _ => Nat.mod_lt _ (by omega)) hx
      rw [items] at hx
      simp only [itemsTest0,List.mem_cons] at hx
      rcases hx with p | p | p | hx
      · exact row 16 (by decide) p
      · exact query 16 (by decide) p
      · exact query 16 (by decide) p
      split at hx
      case isFalse => exact fail hx
      simp only [itemsTest1,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 24 (by decide) p
      · exact query 24 (by decide) p
      split at hx
      case isFalse => exact fail hx
      simp only [itemsTest2,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 104 (by decide) p
      · exact query 32 (by decide) p
      split at hx
      case isFalse => exact fail hx
      simp only [itemsTest3,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 112 (by decide) p
      · exact query 40 (by decide) p
      split at hx
      · exact exit hx
      · exact fail hx
  simp only [accesses,List.mem_cons] at h
  rcases h with p | h
  · exact query 0 (by decide) p
  split at h
  · exact exit h
  · rw [List.mem_cons] at h
    exact h.elim (query 8 (by decide)) (scan _ _ (fun lt => Nat.mod_lt _ lt))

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


  rcases allowed e m a x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.count*240))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 48))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 22*n+4 := by
  induction n generalizing i with
  | zero => rw [path]; exact Nat.le_refl _
  | succ n ih =>
    have next := ih ((i+1)%a.count)
    have fail : (pathAdvance e a i n (path e m a ((i+1)%a.count) n)).length ≤ 22*n+11 := by
      simp only [pathAdvance,endLog,List.length_cons]
      split
      · simp <;> omega
      · split <;> simp only [List.length_cons] <;> omega
    rw [path]
    simp only [pathTest0,pathTest1,pathTest2,pathTest3,endLog,List.length_cons]
    split
    case isFalse => omega
    split
    case isFalse => simp only [List.length_cons] <;> omega
    split
    case isFalse => simp only [List.length_cons] <;> omega
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    have h := pathSize e m a a.count (start m a)
    simp only [trace,stepBound,List.length_cons]
    split <;> simp only [endLog,List.length_cons,List.length_nil] <;> omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by rw [ref_eq];exact searchBound he _ _ (fun lt => Nat.mod_lt _ lt)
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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have hq (d : Nat) (hd : d+8 ≤ 48) :
      u64At m₁ (a.query+d) = u64At m₂ (a.query+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+d+j) = addr (a.query+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 48))
  have ht (i d : Nat) (lt : i < a.count) (hd : d+8 ≤ 120) :
      u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show atIndex a i+d = a.table+(i*240+d) from Nat.add_assoc ..,
      show addr (a.table+(i*240+d)+j) = addr (a.table+(i*240+d)) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : i*240+d+j < a.count*240))
  have startEq : start m₁ a = start m₂ a := by rw [start,start,hq 8 (by decide)]
  constructor
  · have aux (n i : Nat) (fit : 0 < n → i < a.count) :
        path e₁ m₁ a i n = path e₂ m₂ a i n := by
      induction n generalizing i with
      | zero => simp [path,endLog,hp.1]
      | succ n ih =>
        have lt := fit (by omega)
        have same := ih ((i+1)%a.count) (fun _ => Nat.mod_lt _ (by omega))
        simp only [path,pathTest0,pathTest1,pathTest2,pathTest3,pathAdvance,endLog,hp.1,same,
          hq 16 (by decide),hq 24 (by decide),hq 32 (by decide),hq 40 (by decide),
          ht i 16 lt (by decide),ht i 24 lt (by decide),ht i 104 lt (by decide),ht i 112 lt (by decide)]
    have all := aux a.count (start m₁ a) (fun h => Nat.mod_lt _ h)
    rw [startEq] at all
    simp only [trace,startEq,all,endLog,hp.1]

  · have aux (n i : Nat) (fit : 0 < n → i < a.count) :
        items e₁ m₁ a i n = items e₂ m₂ a i n := by
      induction n generalizing i with
      | zero => simp [items,exitData,hp.2.2.2.2.2.1]
      | succ n ih =>
        have lt := fit (by omega)
        have same := ih ((i+1)%a.count) (fun _ => Nat.mod_lt _ (by omega))
        simp only [items,itemsTest0,itemsTest1,itemsTest2,itemsTest3,itemsAdvance,exitData,hp.2.2.2.2.2.1,same,
          hq 16 (by decide),hq 24 (by decide),hq 32 (by decide),hq 40 (by decide),
          ht i 16 lt (by decide),ht i 24 lt (by decide),ht i 104 lt (by decide),ht i 112 lt (by decide)]
    have all := aux a.count (start m₁ a) (fun h => Nat.mod_lt _ h)
    rw [startEq] at all
    simp only [accesses,startEq,all,exitData,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeNextPeer.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 48 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeNextPeer
