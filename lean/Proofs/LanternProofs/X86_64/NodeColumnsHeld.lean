import LanternReference.NodeRewardEntry
import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.NodeColumnsHeld
import LanternModels.X86_64.lantern_node_columns_heldImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeColumnsHeld

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeColumnsHeld Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_columns_held.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 33*a.count+14



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .r11) (.reg .rcx), 3⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
private def i8 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdx, disp := 8 }), 4⟩
private def atEnd : Instr := ⟨.jcc .ae 113, 2⟩
private def i17 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def i20 : Instr := ⟨.bin .xor .q (.reg .rcx) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i23 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def i27 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i31 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .r8), 3⟩
private def i34 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩
private def i38 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 16 }), 4⟩
private abbrev i42 := i31
private def i45 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 24 }), 4⟩
private def i49 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 24 }), 4⟩
private abbrev i53 := i31
private def i56 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 56 }), 4⟩
private def i60 : Instr := ⟨.bin .xor .q (.reg .r8) (.imm (2)), 4⟩
private abbrev i64 := i31
private def i67 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 32 }), 4⟩
private def i71 : Instr := ⟨.mov .q (.reg .r8) (.imm (-1)), 7⟩
private def i78 : Instr := ⟨.cmov .ne .q .rcx (.reg .r8), 4⟩
private def i82 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def i85 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩
private def i89 : Instr := ⟨.setcc .b (.reg .r8), 4⟩
private def i93 : Instr := ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
private def i96 : Instr := ⟨.bin .or .q (.reg .r10) (.reg .r8), 3⟩
private def i99 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 64), 4⟩
private def i117 : Instr := ⟨.bin .or .q (.reg .r9) (.reg .r8), 3⟩
private def i120 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm (72)), 4⟩
private def i124 : Instr := ⟨.bin .add .q (.reg .rax) (.imm (1)), 4⟩
private def again : Instr := ⟨.jmp (.rel (-119)), 2⟩
private def i130 : Instr := ⟨.bin .xor .q (.reg .r10) (.imm (-1)), 4⟩
private def i134 : Instr := ⟨.bin .xor .q (.reg .r9) (.imm (-1)), 4⟩
private def i138 : Instr := ⟨.bin .and .q (.reg .r10) (.mem { base := some .rdx, disp := 184 }), 7⟩
private def i145 : Instr := ⟨.bin .and .q (.reg .r9) (.mem { base := some .rdx, disp := 192 }), 7⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .r11 }) (.reg .r10), 3⟩
private def publishHi : Instr := ⟨.mov .q (.mem { base := some .r11, disp := 8 }) (.reg .r9), 4⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x49, 0x89, 0xcb]),
   (3, zeroStatus, [0x31, 0xc0]),
   (5, i5, [0x45, 0x31, 0xd2]),
   (8, i8, [0x45, 0x31, 0xc9]),
   (11, countCmp, [0x48, 0x3b, 0x42, 0x08]),
   (15, atEnd, [0x73, 0x71]),
   (17, i17, [0x48, 0x8b, 0x0f]),
   (20, i20, [0x48, 0x33, 0x0e]),
   (23, i23, [0x4c, 0x8b, 0x47, 0x08]),
   (27, i27, [0x4c, 0x33, 0x46, 0x08]),
   (31, i31, [0x4c, 0x09, 0xc1]),
   (34, i34, [0x4c, 0x8b, 0x47, 0x10]),
   (38, i38, [0x4c, 0x33, 0x46, 0x10]),
   (42, i42, [0x4c, 0x09, 0xc1]),
   (45, i45, [0x4c, 0x8b, 0x47, 0x18]),
   (49, i49, [0x4c, 0x33, 0x46, 0x18]),
   (53, i53, [0x4c, 0x09, 0xc1]),
   (56, i56, [0x4c, 0x8b, 0x47, 0x38]),
   (60, i60, [0x49, 0x83, 0xf0, 0x02]),
   (64, i64, [0x4c, 0x09, 0xc1]),
   (67, i67, [0x48, 0x8b, 0x4f, 0x20]),
   (71, i71, [0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (78, i78, [0x49, 0x0f, 0x45, 0xc8]),
   (82, i82, [0x45, 0x31, 0xc0]),
   (85, i85, [0x48, 0x83, 0xf9, 0x40]),
   (89, i89, [0x41, 0x0f, 0x92, 0xc0]),
   (93, i93, [0x49, 0xd3, 0xe0]),
   (96, i96, [0x4d, 0x09, 0xc2]),
   (99, i99, [0x48, 0x83, 0xe9, 0x40]),
   (103, i82, [0x45, 0x31, 0xc0]),
   (106, i85, [0x48, 0x83, 0xf9, 0x40]),
   (110, i89, [0x41, 0x0f, 0x92, 0xc0]),
   (114, i93, [0x49, 0xd3, 0xe0]),
   (117, i117, [0x4d, 0x09, 0xc1]),
   (120, i120, [0x48, 0x83, 0xc7, 0x48]),
   (124, i124, [0x48, 0x83, 0xc0, 0x01]),
   (128, again, [0xeb, 0x89]),
   (130, i130, [0x49, 0x83, 0xf2, 0xff]),
   (134, i134, [0x49, 0x83, 0xf1, 0xff]),
   (138, i138, [0x4c, 0x23, 0x92, 0xb8, 0x00, 0x00, 0x00]),
   (145, i145, [0x4c, 0x23, 0x8a, 0xc0, 0x00, 0x00, 0x00]),
   (152, publish, [0x4d, 0x89, 0x13]),
   (155, publishHi, [0x4d, 0x89, 0x4b, 0x08]),
   (159, zeroStatus, [0x31, 0xc0]),
   (161, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 162 := by decide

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

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .r11) (s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem storeHiStep {s : Cpu} (h : s.ms = none) :
    X86.step publishHi s =
      (s.writeMem .q (s.regs.get .r11 + 8) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publishHi, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def partialOut (e : Env) (a : Args) (v : Nat × Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v.1)

private def output (e : Env) (a : Args) (v : Nat × Nat) :=
  (partialOut e a v).writeSize .q (addr (a.out+8)) (addr v.2)

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat × Nat) (tr : Log) (acc : List DataAccess) : Prop :=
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

private theorem unchangedLow {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat × Nat}
    (q : Val) (hq : ¬Within a.out 16 q) : (partialOut e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ (show Fits a.out 8 from by have := he.outFits;unfold Fits at *;omega) q
    (by unfold Within at *;omega)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat × Nat}
    (q : Val) (hq : ¬Within a.out 16 q) : (output e a v).read q = e.cpu.mem.read q :=
  (writeSize_q_unchanged _ _ _ (show Fits (a.out+8) 8 from by have := he.outFits;unfold Fits at *;omega)
    q (by unfold Within at *;omega)).trans (unchangedLow he q hq)

private theorem afterLow {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat × Nat) : bytesLoaded imageBytes e.base (partialOut e a v) := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchangedLow he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat × Nat) : bytesLoaded imageBytes e.base (output e a v) := by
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
    (fits : i + op.len ≤ 162) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat × Nat} {rest : Log} {remaining : List DataAccess}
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
    (v : Nat × Nat) (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 162)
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

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s =
      (s.setReg .q .rcx ((s.mem.readSize .q (s.regs.get .rdi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 0))) s.undefBit.1 s.flags)).setReg .q .rcx (s.regs.get .rcx ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 8))) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i31Step {s : Cpu} (h : s.ms = none) :
    X86.step i31 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .rcx (s.regs.get .rcx ||| s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i34Step {s : Cpu} (h : s.ms = none) :
    X86.step i34 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 16))) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i49Step {s : Cpu} (h : s.ms = none) :
    X86.step i49 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 24))) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdi + addr 56)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 ^^^ 2#64) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 ^^^ 2#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s =
      (s.setReg .q .rcx ((s.mem.readSize .q (s.regs.get .rdi + addr 32)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s =
      (s.setReg .q .r8 ((-1))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r8 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s =
      (s.setReg .b .r8 (if Cc.eval .b s.flags then 1#64 else 0#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 ||| s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 ||| s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i120Step {s : Cpu} (h : s.ms = none) :
    X86.step i120 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (72#64) s.flags)).setReg .q .rdi (s.regs.get .rdi + 72#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i120,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i124Step {s : Cpu} (h : s.ms = none) :
    X86.step i124 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax (s.regs.get .rax + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i124,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i117Step {s : Cpu} (h : s.ms = none) :
    X86.step i117 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i117,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i130Step {s : Cpu} (h : s.ms = none) :
    X86.step i130 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 ^^^ BitVec.allOnes 64) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 ^^^ BitVec.allOnes 64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i130,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i134Step {s : Cpu} (h : s.ms = none) :
    X86.step i134 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ^^^ BitVec.allOnes 64) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ^^^ BitVec.allOnes 64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i134,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i138Step {s : Cpu} (h : s.ms = none) :
    X86.step i138 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& (s.mem.readSize .q (s.regs.get .rdx + addr 184))) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 &&& (s.mem.readSize .q (s.regs.get .rdx + addr 184)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i138,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i145Step {s : Cpu} (h : s.ms = none) :
    X86.step i145 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& (s.mem.readSize .q (s.regs.get .rdx + addr 192))) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 &&& (s.mem.readSize .q (s.regs.get .rdx + addr 192)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i99Step {s : Cpu} (h : s.ms = none) :
    X86.step i99 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (64#64) s.flags)).setReg .q .rcx (s.regs.get .rcx - 64#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i99,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i78Step {s : Cpu} (h : s.ms = none) :
    X86.step i78 s =
      (s.setReg .q .rcx (if Cc.eval .ne s.flags then s.regs.get .r8 else s.regs.get .rcx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]
  <;> split <;> rfl

private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step i85 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) 64#64 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rdx + 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]


open Lantern.Proofs.X86_64.lantern_trie_hp
  (byCount byCountR dynamicRStep dynamicStep readCount readCountR shifted shrStep)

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

private theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = ((s.mem.readSize .q (s.regs.get .rdi + addr 0))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .rcx ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i31Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i31 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .rcx ||| s.regs.get .r8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i31Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i34Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 16))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i34Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 16))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i38Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i45Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 24))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i45Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i49Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi + addr 24))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i49Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdi + addr 56))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i56Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 ^^^ 2#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i60Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = ((s.mem.readSize .q (s.regs.get .rdi + addr 32))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (BitVec.allOnes 64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i71Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (0) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s)
    (zero : s.regs.get .r8 = 0) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (if Cc.eval .b s.flags then 1#64 else 0#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i89Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · change Value.writeView .b (s.regs.get .r8) _ = _
    rw [zero]
    split <;> rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 ||| s.regs.get .r8) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i120Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i120 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + 72#64) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i120Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i124Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i124 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i124Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i117Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i117 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.regs.get .r8) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i117Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i130Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i130 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 ^^^ BitVec.allOnes 64) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i130Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i134Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i134 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ^^^ BitVec.allOnes 64) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i134Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i138Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i138 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.regs.get .r10 &&& (s.mem.readSize .q (s.regs.get .rdx + addr 184))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i138Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i145Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i145 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 &&& (s.mem.readSize .q (s.regs.get .rdx + addr 192))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i145Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i99Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i99 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 64#64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i99Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 <<< ((s.regs.get .rcx).toNat % 64)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have eq : step i93 s = byCount s ((s.regs.get .rcx).toNat % 64) := dynamicStep s h.live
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

private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+4) mem ∧ Cc.eval .b b.flags = decide (s.regs.get .rcx < 64#64) ∧ b.regs = s.regs := by
  rw [hb,i85Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow _ _ _

private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (if Cc.eval .ne s.flags then s.regs.get .r8 else s.regs.get .rcx) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i78Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private def endLog (e : Env) : Log :=
  [(e.base+152,publish),(e.base+155,publishHi),(e.base+159,zeroStatus),(e.base+161,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 152 e.cpu.mem)
    (out : b.regs.get .r11 = addr a.out) (v : Nat × Nat)
    (lo : b.regs.get .r10 = addr v.1) (hi : b.regs.get .r9 = addr v.2) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step publishHi c := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step zeroStatus d := ⟨_,rfl⟩
  have C : At e c 155 (partialOut e a v) := by
    rw [hc,storeStep B.live]
    refine ⟨B.live,?_,?_,B.regs,B.direction,B.fp⟩
    · change b.rip + addr 3 = _
      rw [B.pc,BitVec.add_assoc];rfl
    · change b.mem.writeSize .q _ _ = _
      rw [B.memory,out,lo];rfl
  have keep : c.regs = b.regs := by rw [hc,storeStep B.live];rfl
  have dest : c.regs.get .r11 + 8 = addr (a.out+8) := by
    rw [keep,out];exact (BitVec.ofNat_add ..).symm
  have D : At e d 159 (output e a v) := by
    rw [hd,storeHiStep C.live]
    refine ⟨C.live,?_,?_,C.regs,C.direction,C.fp⟩
    · change c.rip + addr 4 = _
      rw [C.pc,BitVec.add_assoc];rfl
    · change c.mem.writeSize .q _ _ = _
      rw [C.memory,dest,keep,hi];rfl
  have w : accessOf publish b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,out]
  have w' : accessOf publishHi c = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publishHi,Ea.addr,Ea.offset]
    exact dest
  obtain ⟨T,z,_⟩ := zeroStatusWrite D ht
  have last := done he ha v 161 rfl (by decide) t T z
  have clear := prepend ha D (D.memory.symm ▸ afterStore he ha v) rfl (by decide) ht
    rfl rfl rfl (items := []) rfl last
  have upper := prepend ha C (C.memory.symm ▸ afterLow he ha v) rfl (by decide) hd rfl rfl rfl w' clear
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w upper

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 128 e.cpu.mem) (ht : t = step again s) :
    At e t 11 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-119) = e.base + addr 11 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-119)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨11,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-119) live canon]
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
    (i : Nat) (le : i ≤ a.count) (s b t : Cpu) (h : At e s 11 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (hb : b = step countCmp s) (ht : t = step atEnd b) :
    At e b 15 e.cpu.mem ∧ At e t (if a.count ≤ i then 130 else 17) e.cpu.mem ∧
    t.regs = s.regs ∧ accessOf countCmp s = [⟨false,addr (a.query+8),8⟩] := by
  have B : At e b 15 e.cpu.mem := by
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
  have fall : b.rip + addr 2 = e.base + addr 17 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 113 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 113) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ i then e.base+addr 130 else e.base+addr 17} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ i then 130 else 17) e.cpu.mem := by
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
  | _, 0 => (e.base+addr 11,countCmp) :: (e.base+addr 15,atEnd) :: (e.base+addr 130,i130) :: (e.base+addr 134,i134) :: (e.base+addr 138,i138) ::
      (e.base+addr 145,i145) :: endLog e
  | i, n+1 => (e.base+addr 11,countCmp) :: (e.base+addr 15,atEnd) :: (e.base+addr 17,i17) ::
      (e.base+addr 20,i20) :: (e.base+addr 23,i23) :: (e.base+addr 27,i27) ::
      (e.base+addr 31,i31) :: (e.base+addr 34,i34) :: (e.base+addr 38,i38) ::
      (e.base+addr 42,i42) :: (e.base+addr 45,i45) :: (e.base+addr 49,i49) ::
      (e.base+addr 53,i53) :: (e.base+addr 56,i56) :: (e.base+addr 60,i60) ::
      (e.base+addr 64,i64) :: (e.base+addr 67,i67) :: (e.base+addr 71,i71) ::
      (e.base+addr 78,i78) :: (e.base+addr 82,i82) :: (e.base+addr 85,i85) ::
      (e.base+addr 89,i89) :: (e.base+addr 93,i93) :: (e.base+addr 96,i96) ::
      (e.base+addr 99,i99) :: (e.base+addr 103,i82) :: (e.base+addr 106,i85) ::
      (e.base+addr 110,i89) :: (e.base+addr 114,i93) :: (e.base+addr 117,i117) ::
      (e.base+addr 120,i120) :: (e.base+addr 124,i124) :: (e.base+addr 128,again) ::
      path e a (i+1) n

def items (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (a.query+8),8⟩ :: ⟨false,addr (a.query+184),8⟩ :: ⟨false,addr (a.query+192),8⟩ :: exitData e a
  | i, n+1 => ⟨false,addr (a.query+8),8⟩ :: ⟨false,addr (atIndex a i+0),8⟩ :: ⟨false,addr (a.root+0),8⟩ ::
      ⟨false,addr (atIndex a i+8),8⟩ :: ⟨false,addr (a.root+8),8⟩ :: ⟨false,addr (atIndex a i+16),8⟩ ::
      ⟨false,addr (a.root+16),8⟩ :: ⟨false,addr (atIndex a i+24),8⟩ :: ⟨false,addr (a.root+24),8⟩ ::
      ⟨false,addr (atIndex a i+56),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 11 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    s.regs.get .r11 = addr a.out → ∀ w z, s.regs.get .r10 = w → s.regs.get .r9 = z →
    Runs e a s (search m a i n w z) (path e a i n) (items e a i n)

private theorem conclude {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s130 : Cpu) (H130 : At e s130 130 e.cpu.mem) (out : s130.regs.get .r11 = addr a.out)
    (lo hi : Val) (low : s130.regs.get .r10 = lo) (high : s130.regs.get .r9 = hi) :
    Runs e a s130 (answer m a lo hi)
      ((e.base+addr 130,i130) :: (e.base+addr 134,i134) :: (e.base+addr 138,i138) ::
      (e.base+addr 145,i145) :: endLog e)
      (⟨false,addr (a.query+184),8⟩ :: ⟨false,addr (a.query+192),8⟩ :: exitData e a) := by
  obtain ⟨s134,eq130⟩ : ∃ b, b = step i130 s130 := ⟨_,rfl⟩
  obtain ⟨H134,set130,keep130⟩ := i130Write H130 eq130
  obtain ⟨s138,eq134⟩ : ∃ b, b = step i134 s134 := ⟨_,rfl⟩
  obtain ⟨H138,set134,keep134⟩ := i134Write H134 eq134
  obtain ⟨s145,eq138⟩ : ∃ b, b = step i138 s138 := ⟨_,rfl⟩
  obtain ⟨H145,set138,keep138⟩ := i138Write H138 eq138
  have ptr138 : s138.regs.get .rdx + addr 184 = addr (a.query+184) := by
    rw [query ha H138,← BitVec.ofNat_add]
  have read138 : s138.mem.readSize .q (s138.regs.get .rdx + addr 184) = addr (u64At m (a.query+184)) := by
    rw [ptr138,H138.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+184) 8 by
      have hfit := he.queryFit;unfold Fits at hfit ⊢;omega)
  have obs138 : accessOf i138 s138 = [⟨false,addr (a.query+184),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i138,Ea.addr,Ea.offset]
    simpa [addr] using ptr138
  obtain ⟨s152,eq145⟩ : ∃ b, b = step i145 s145 := ⟨_,rfl⟩
  obtain ⟨H152,set145,keep145⟩ := i145Write H145 eq145
  have ptr145 : s145.regs.get .rdx + addr 192 = addr (a.query+192) := by
    rw [query ha H145,← BitVec.ofNat_add]
  have read145 : s145.mem.readSize .q (s145.regs.get .rdx + addr 192) = addr (u64At m (a.query+192)) := by
    rw [ptr145,H145.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+192) 8 by
      have hfit := he.queryFit;unfold Fits at hfit ⊢;omega)
  have obs145 : accessOf i145 s145 = [⟨false,addr (a.query+192),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset]
    simpa [addr] using ptr145
  have tail := finish he ha s152 H152 (by rw [keep145 .r11 (by decide),keep138 .r11 (by decide),keep134 .r11 (by decide),keep130 .r11 (by decide),out]) (answer m a lo hi)
    (by rw [keep145 .r10 (by decide),set138,keep134 .r10 (by decide),set130,low,read138]
        simp only [answer,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        <;> rfl)
    (by rw [set145,keep138 .r9 (by decide),set134,keep130 .r9 (by decide),high,read145]
        simp only [answer,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        <;> rfl)
  have run145 := prepend ha H145 (loaded ha H145) (op := i145) rfl (by decide) eq145 rfl rfl rfl obs145 tail
  have run138 := prepend ha H138 (loaded ha H138) (op := i138) rfl (by decide) eq138 rfl rfl rfl obs138 run145
  have run134 := prepend ha H134 (loaded ha H134) (op := i134) rfl (by decide) eq134 rfl rfl rfl (items := []) rfl run138
  have run130 := prepend ha H130 (loaded ha H130) (op := i130) rfl (by decide) eq130 rfl rfl rfl (items := []) rfl run134
  exact run130

private def selected (m : Memory) (a : Args) (i : Nat) :=
  if diff m a i = 0#64 then indexWord m a i else BitVec.allOnes 64

private def includeBit (x : Val) :=
  (if x < 64#64 then 1#64 else 0#64) <<< (x.toNat % 64)

private theorem testHalf (m : Memory) (a : Args) (i : Nat) (u : Bool) :
    mismatch m a i u = 0#64 ↔ diff m a i = 0#64 ∧ (indexWord m a i).toNat / 64 = part u := by
  have hu : (addr (part u)).toNat = part u := by cases u <;> rfl
  rw [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,and_congr_right_iff]
  intro _
  rw [← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hu]

private theorem upperTest (x : Val) :
    (x - 64#64 < 64#64 ↔ x.toNat / 64 = 1) ∧ (x - 64#64).toNat % 64 = x.toNat % 64 := by
  have := x.isLt
  rw [BitVec.lt_def,BitVec.toNat_sub]
  change (((2^64 - 64 + x.toNat) % 2^64 < 64) ↔ x.toNat / 64 = 1) ∧
    (2^64 - 64 + x.toNat) % 2^64 % 64 = x.toNat % 64
  omega

private theorem lowBit (m : Memory) (a : Args) (i : Nat) :
    includeBit (selected m a i) = bit m a i false := by
  unfold includeBit selected bit
  simp only [testHalf]
  by_cases h : diff m a i = 0#64
  · rw [ite_eq_left h]
    have hlow : indexWord m a i < 64#64 ↔ (indexWord m a i).toNat / 64 = 0 := by
      rw [BitVec.lt_def]; change (_ < 64) ↔ (_ = 0);omega
    simp only [hlow,h,true_and,show part false = 0 from rfl]
  · simp [h]

private theorem highBit (m : Memory) (a : Args) (i : Nat) :
    includeBit (selected m a i - 64#64) = bit m a i true := by
  unfold includeBit selected bit
  simp only [testHalf]
  by_cases h : diff m a i = 0#64
  · rw [ite_eq_left h]
    simp only [(upperTest _).1,(upperTest _).2,h,true_and,show part true = 1 from rfl]
  · rw [ite_eq_right h,ite_eq_right (by simp [h] : ¬(diff m a i = 0#64 ∧ (indexWord m a i).toNat / 64 = part true)),BitVec.zero_shiftLeft]
    decide

private theorem scan117 {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (_lt : i < a.count) (next : Chain e m a (i+1) n)
    (s117 : Cpu) (H117 : At e s117 117 e.cpu.mem) (ix : s117.regs.get .rax = addr i)
    (row : s117.regs.get .rdi = addr (atIndex a i)) (out : s117.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s117.regs.get .r10 = acc) (high : s117.regs.get .r9 = hi)
    (scratch : s117.regs.get .r8 = bit m a i true) :
    Runs e a s117 (search m a (i+1) n acc (hi ||| bit m a i true))
      ((e.base+addr 117,i117) :: (e.base+addr 120,i120) :: (e.base+addr 124,i124) ::
      (e.base+addr 128,again) :: path e a (i+1) n)
      (items e a (i+1) n) := by
  obtain ⟨s120,eq117⟩ : ∃ b, b = step i117 s117 := ⟨_,rfl⟩
  obtain ⟨H120,set117,keep117⟩ := i117Write H117 eq117
  have val117 : s120.regs.get .r9 = hi ||| bit m a i true := by
    rw [set117,high,scratch]
  obtain ⟨s124,eq120⟩ : ∃ b, b = step i120 s120 := ⟨_,rfl⟩
  obtain ⟨H124,set120,keep120⟩ := i120Write H120 eq120
  have val120 : s124.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [set120,keep117 .rdi (by decide),row]
    rw [show 72#64 = addr a.stride from rfl,← BitVec.ofNat_add,nextIndex]
    <;> rfl
  obtain ⟨s128,eq124⟩ : ∃ b, b = step i124 s124 := ⟨_,rfl⟩
  obtain ⟨H128,set124,keep124⟩ := i124Write H124 eq124
  have val124 : s128.regs.get .rax = addr (i+1) := by
    rw [set124,keep120 .rax (by decide),keep117 .rax (by decide),ix]
    rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s11,eq128⟩ : ∃ b, b = step again s128 := ⟨_,rfl⟩
  obtain ⟨H11,regs128⟩ := back ha H128 eq128
  have tail := next s11 H11
    (by rw [regs128,val124]) (by rw [regs128,keep124 .rdi (by decide),val120])
    (by rw [regs128,keep124 .r11 (by decide),keep120 .r11 (by decide),keep117 .r11 (by decide),out])
    acc (hi ||| bit m a i true)
    (by rw [regs128,keep124 .r10 (by decide),keep120 .r10 (by decide),keep117 .r10 (by decide),bits])
    (by rw [regs128,keep124 .r9 (by decide),keep120 .r9 (by decide),val117])
  have run128 := prepend ha H128 (loaded ha H128) (op := again) rfl (by decide) eq128 rfl rfl rfl (items := []) rfl tail
  have run124 := prepend ha H124 (loaded ha H124) (op := i124) rfl (by decide) eq124 rfl rfl rfl (items := []) rfl run128
  have run120 := prepend ha H120 (loaded ha H120) (op := i120) rfl (by decide) eq120 rfl rfl rfl (items := []) rfl run124
  have run117 := prepend ha H117 (loaded ha H117) (op := i117) rfl (by decide) eq117 rfl rfl rfl (items := []) rfl run120
  exact run117

private theorem scan103 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s103 : Cpu) (H103 : At e s103 103 e.cpu.mem) (ix : s103.regs.get .rax = addr i)
    (row : s103.regs.get .rdi = addr (atIndex a i)) (out : s103.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s103.regs.get .r10 = acc) (high : s103.regs.get .r9 = hi)
    (idx : s103.regs.get .rcx = selected m a i - 64#64) :
    Runs e a s103 (search m a (i+1) n acc (hi ||| bit m a i true))
      ((e.base+addr 103,i82) :: (e.base+addr 106,i85) :: (e.base+addr 110,i89) ::
      (e.base+addr 114,i93) :: (e.base+addr 117,i117) :: (e.base+addr 120,i120) ::
      (e.base+addr 124,i124) :: (e.base+addr 128,again) :: path e a (i+1) n)
      (items e a (i+1) n) := by
  obtain ⟨s106,eq103⟩ : ∃ b, b = step i82 s103 := ⟨_,rfl⟩
  obtain ⟨H106,set103,keep103⟩ := i82Write H103 eq103
  obtain ⟨s110,eq106⟩ : ∃ b, b = step i85 s106 := ⟨_,rfl⟩
  obtain ⟨H110,set106,regs106⟩ := i85Write H106 eq106
  obtain ⟨s114,eq110⟩ : ∃ b, b = step i89 s110 := ⟨_,rfl⟩
  obtain ⟨H114,set110,keep110⟩ := i89Write H110 eq110 (by rw [regs106,set103])
  obtain ⟨s117,eq114⟩ : ∃ b, b = step i93 s114 := ⟨_,rfl⟩
  obtain ⟨H117,set114,keep114⟩ := i93Write H114 eq114
  have val114 : s117.regs.get .r8 = bit m a i true := by
    rw [set114,set110,set106,keep110 .rcx (by decide),regs106,keep103 .rcx (by decide),idx]
    simp only [decide_eq_true_eq]
    exact highBit m a i
  have tail := scan117 he ha i n lt next s117 H117
    (by rw [keep114 .rax (by decide),keep110 .rax (by decide),regs106,keep103 .rax (by decide),ix])
    (by rw [keep114 .rdi (by decide),keep110 .rdi (by decide),regs106,keep103 .rdi (by decide),row])
    (by rw [keep114 .r11 (by decide),keep110 .r11 (by decide),regs106,keep103 .r11 (by decide),out])
    acc hi (by rw [keep114 .r10 (by decide),keep110 .r10 (by decide),regs106,keep103 .r10 (by decide),bits])
    (by rw [keep114 .r9 (by decide),keep110 .r9 (by decide),regs106,keep103 .r9 (by decide),high])
    val114
  have run114 := prepend ha H114 (loaded ha H114) (op := i93) rfl (by decide) eq114 rfl rfl rfl (items := []) rfl tail
  have run110 := prepend ha H110 (loaded ha H110) (op := i89) rfl (by decide) eq110 rfl rfl rfl (items := []) rfl run114
  have run106 := prepend ha H106 (loaded ha H106) (op := i85) rfl (by decide) eq106 rfl rfl rfl (items := []) rfl run110
  have run103 := prepend ha H103 (loaded ha H103) (op := i82) rfl (by decide) eq103 rfl rfl rfl (items := []) rfl run106
  exact run103

private theorem scan82 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s82 : Cpu) (H82 : At e s82 82 e.cpu.mem) (ix : s82.regs.get .rax = addr i)
    (row : s82.regs.get .rdi = addr (atIndex a i)) (out : s82.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s82.regs.get .r10 = acc) (high : s82.regs.get .r9 = hi)
    (idx : s82.regs.get .rcx = selected m a i) :
    Runs e a s82 (search m a i (n+1) acc hi)
      ((e.base+addr 82,i82) :: (e.base+addr 85,i85) :: (e.base+addr 89,i89) ::
      (e.base+addr 93,i93) :: (e.base+addr 96,i96) :: (e.base+addr 99,i99) ::
      (e.base+addr 103,i82) :: (e.base+addr 106,i85) :: (e.base+addr 110,i89) ::
      (e.base+addr 114,i93) :: (e.base+addr 117,i117) :: (e.base+addr 120,i120) ::
      (e.base+addr 124,i124) :: (e.base+addr 128,again) :: path e a (i+1) n)
      (items e a (i+1) n) := by
  obtain ⟨s85,eq82⟩ : ∃ b, b = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H85,set82,keep82⟩ := i82Write H82 eq82
  obtain ⟨s89,eq85⟩ : ∃ b, b = step i85 s85 := ⟨_,rfl⟩
  obtain ⟨H89,set85,regs85⟩ := i85Write H85 eq85
  obtain ⟨s93,eq89⟩ : ∃ b, b = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H93,set89,keep89⟩ := i89Write H89 eq89 (by rw [regs85,set82])
  obtain ⟨s96,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,keep93⟩ := i93Write H93 eq93
  have val93 : s96.regs.get .r8 = bit m a i false := by
    rw [set93,set89,set85,keep89 .rcx (by decide),regs85,keep82 .rcx (by decide),idx]
    simp only [decide_eq_true_eq]
    exact lowBit m a i
  obtain ⟨s99,eq96⟩ : ∃ b, b = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H99,set96,keep96⟩ := i96Write H96 eq96
  obtain ⟨s103,eq99⟩ : ∃ b, b = step i99 s99 := ⟨_,rfl⟩
  obtain ⟨H103,set99,keep99⟩ := i99Write H99 eq99
  have tail := scan103 he ha i n lt next s103 H103
    (by rw [keep99 .rax (by decide),keep96 .rax (by decide),keep93 .rax (by decide),keep89 .rax (by decide),regs85,keep82 .rax (by decide),ix])
    (by rw [keep99 .rdi (by decide),keep96 .rdi (by decide),keep93 .rdi (by decide),keep89 .rdi (by decide),regs85,keep82 .rdi (by decide),row])
    (by rw [keep99 .r11 (by decide),keep96 .r11 (by decide),keep93 .r11 (by decide),keep89 .r11 (by decide),regs85,keep82 .r11 (by decide),out])
    (acc ||| bit m a i false) hi
    (by rw [keep99 .r10 (by decide),set96,keep93 .r10 (by decide),keep89 .r10 (by decide),regs85,keep82 .r10 (by decide),bits,val93])
    (by rw [keep99 .r9 (by decide),keep96 .r9 (by decide),keep93 .r9 (by decide),keep89 .r9 (by decide),regs85,keep82 .r9 (by decide),high])
    (by rw [set99,keep96 .rcx (by decide),keep93 .rcx (by decide),keep89 .rcx (by decide),regs85,keep82 .rcx (by decide),idx])
  rw [more]
  have run99 := prepend ha H99 (loaded ha H99) (op := i99) rfl (by decide) eq99 rfl rfl rfl (items := []) rfl tail
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run99
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
  have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by decide) eq89 rfl rfl rfl (items := []) rfl run93
  have run85 := prepend ha H85 (loaded ha H85) (op := i85) rfl (by decide) eq85 rfl rfl rfl (items := []) rfl run89
  have run82 := prepend ha H82 (loaded ha H82) (op := i82) rfl (by decide) eq82 rfl rfl rfl (items := []) rfl run85
  exact run82

private theorem scan67 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s67 : Cpu) (H67 : At e s67 67 e.cpu.mem) (ix : s67.regs.get .rax = addr i)
    (row : s67.regs.get .rdi = addr (atIndex a i)) (out : s67.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s67.regs.get .r10 = acc) (high : s67.regs.get .r9 = hi)
    (hd : Cc.eval .ne s67.flags = !(decide (diff m a i = 0#64))) :
    Runs e a s67 (search m a i (n+1) acc hi)
      ((e.base+addr 67,i67) :: (e.base+addr 71,i71) :: (e.base+addr 78,i78) ::
      (e.base+addr 82,i82) :: (e.base+addr 85,i85) :: (e.base+addr 89,i89) ::
      (e.base+addr 93,i93) :: (e.base+addr 96,i96) :: (e.base+addr 99,i99) ::
      (e.base+addr 103,i82) :: (e.base+addr 106,i85) :: (e.base+addr 110,i89) ::
      (e.base+addr 114,i93) :: (e.base+addr 117,i117) :: (e.base+addr 120,i120) ::
      (e.base+addr 124,i124) :: (e.base+addr 128,again) :: path e a (i+1) n)
      (⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n) := by
  obtain ⟨s71,eq67⟩ : ∃ b, b = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H71,set67,keep67⟩ := i67Write H67 eq67
  have ptr67 : s67.regs.get .rdi + addr 32 = addr (atIndex a i+32) := by
    rw [row,← BitVec.ofNat_add]
  have read67 : s67.mem.readSize .q (s67.regs.get .rdi + addr 32) = addr (u64At m (atIndex a i+32)) := by
    rw [ptr67,H67.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+32) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs67 : accessOf i67 s67 = [⟨false,addr (atIndex a i+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset]
    simpa [addr] using ptr67
  have val67 : s71.regs.get .rcx = indexWord m a i := by
    rw [set67,read67]
    <;> rfl
  obtain ⟨s78,eq71⟩ : ∃ b, b = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H78,set71,keep71⟩ := i71Write H71 eq71
  obtain ⟨s82,eq78⟩ : ∃ b, b = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H82,set78,keep78⟩ := i78Write H78 eq78
  have flags : s78.flags = s67.flags := by rw [eq71,i71Step H71.live,eq67,i67Step H67.live];rfl
  have idx : s82.regs.get .rcx = selected m a i := by
    rw [set78,flags,hd,set71,keep71 .rcx (by decide),val67]
    by_cases h : diff m a i = 0#64 <;> simp [selected,h]
  have tail := scan82 he ha i n lt next s82 H82
    (by rw [keep78 .rax (by decide),keep71 .rax (by decide),keep67 .rax (by decide),ix])
    (by rw [keep78 .rdi (by decide),keep71 .rdi (by decide),keep67 .rdi (by decide),row])
    (by rw [keep78 .r11 (by decide),keep71 .r11 (by decide),keep67 .r11 (by decide),out])
    acc hi (by rw [keep78 .r10 (by decide),keep71 .r10 (by decide),keep67 .r10 (by decide),bits])
    (by rw [keep78 .r9 (by decide),keep71 .r9 (by decide),keep67 .r9 (by decide),high])
    idx
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by decide) eq78 rfl rfl rfl (items := []) rfl tail
  have run71 := prepend ha H71 (loaded ha H71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run78
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by decide) eq67 rfl rfl rfl obs67 run71
  exact run67

private theorem scan56 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s56 : Cpu) (H56 : At e s56 56 e.cpu.mem) (ix : s56.regs.get .rax = addr i)
    (row : s56.regs.get .rdi = addr (atIndex a i)) (out : s56.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s56.regs.get .r10 = acc) (high : s56.regs.get .r9 = hi)
    (diff : s56.regs.get .rcx = rootDiff m (atIndex a i) a.root) :
    Runs e a s56 (search m a i (n+1) acc hi)
      ((e.base+addr 56,i56) :: (e.base+addr 60,i60) :: (e.base+addr 64,i64) ::
      (e.base+addr 67,i67) :: (e.base+addr 71,i71) :: (e.base+addr 78,i78) ::
      (e.base+addr 82,i82) :: (e.base+addr 85,i85) :: (e.base+addr 89,i89) ::
      (e.base+addr 93,i93) :: (e.base+addr 96,i96) :: (e.base+addr 99,i99) ::
      (e.base+addr 103,i82) :: (e.base+addr 106,i85) :: (e.base+addr 110,i89) ::
      (e.base+addr 114,i93) :: (e.base+addr 117,i117) :: (e.base+addr 120,i120) ::
      (e.base+addr 124,i124) :: (e.base+addr 128,again) :: path e a (i+1) n)
      (⟨false,addr (atIndex a i+56),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n) := by
  obtain ⟨s60,eq56⟩ : ∃ b, b = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H60,set56,keep56⟩ := i56Write H56 eq56
  have ptr56 : s56.regs.get .rdi + addr 56 = addr (atIndex a i+56) := by
    rw [row,← BitVec.ofNat_add]
  have read56 : s56.mem.readSize .q (s56.regs.get .rdi + addr 56) = addr (u64At m (atIndex a i+56)) := by
    rw [ptr56,H56.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+56) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs56 : accessOf i56 s56 = [⟨false,addr (atIndex a i+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset]
    simpa [addr] using ptr56
  have val56 : s60.regs.get .r8 = addr (u64At m (atIndex a i+56)) := by
    rw [set56,read56]
    <;> rfl
  obtain ⟨s64,eq60⟩ : ∃ b, b = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H64,set60,keep60⟩ := i60Write H60 eq60
  have val60 : s64.regs.get .r8 = (addr (u64At m (atIndex a i + 56)) ^^^ 2#64) := by
    rw [set60,val56]
    <;> rfl
  obtain ⟨s67,eq64⟩ : ∃ b, b = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H67,set64,keep64⟩ := i31Write H64 eq64
  have val64 : s67.regs.get .rcx = rootDiff m (atIndex a i) a.root ||| (addr (u64At m (atIndex a i + 56)) ^^^ 2#64) := by
    rw [set64,keep60 .rcx (by decide),keep56 .rcx (by decide),diff,val60]
    <;> rfl
  have tail := scan67 he ha i n lt next s67 H67
    (by rw [keep64 .rax (by decide),keep60 .rax (by decide),keep56 .rax (by decide),ix])
    (by rw [keep64 .rdi (by decide),keep60 .rdi (by decide),keep56 .rdi (by decide),row])
    (by rw [keep64 .r11 (by decide),keep60 .r11 (by decide),keep56 .r11 (by decide),out])
    acc hi (by rw [keep64 .r10 (by decide),keep60 .r10 (by decide),keep56 .r10 (by decide),bits])
    (by rw [keep64 .r9 (by decide),keep60 .r9 (by decide),keep56 .r9 (by decide),high])
    (by
      change Cc.eval .ne s67.flags = _
      rw [eq64,i31Step H64.live,keep60 .rcx (by decide),keep56 .rcx (by decide),diff,val60]
      simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
      simp only [NodeColumnsHeld.diff,Bool.not_inj]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
      by_cases h : rootDiff m (atIndex a i) a.root = 0#64 <;> simp [h])
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by decide) eq64 rfl rfl rfl (items := []) rfl tail
  have run60 := prepend ha H60 (loaded ha H60) (op := i60) rfl (by decide) eq60 rfl rfl rfl (items := []) rfl run64
  have run56 := prepend ha H56 (loaded ha H56) (op := i56) rfl (by decide) eq56 rfl rfl rfl obs56 run60
  exact run56

private theorem scan34 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s34 : Cpu) (H34 : At e s34 34 e.cpu.mem) (ix : s34.regs.get .rax = addr i)
    (row : s34.regs.get .rdi = addr (atIndex a i)) (out : s34.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s34.regs.get .r10 = acc) (high : s34.regs.get .r9 = hi)
    (diff : s34.regs.get .rcx = (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8))) :
    Runs e a s34 (search m a i (n+1) acc hi)
      ((e.base+addr 34,i34) :: (e.base+addr 38,i38) :: (e.base+addr 42,i42) ::
      (e.base+addr 45,i45) :: (e.base+addr 49,i49) :: (e.base+addr 53,i53) ::
      (e.base+addr 56,i56) :: (e.base+addr 60,i60) :: (e.base+addr 64,i64) ::
      (e.base+addr 67,i67) :: (e.base+addr 71,i71) :: (e.base+addr 78,i78) ::
      (e.base+addr 82,i82) :: (e.base+addr 85,i85) :: (e.base+addr 89,i89) ::
      (e.base+addr 93,i93) :: (e.base+addr 96,i96) :: (e.base+addr 99,i99) ::
      (e.base+addr 103,i82) :: (e.base+addr 106,i85) :: (e.base+addr 110,i89) ::
      (e.base+addr 114,i93) :: (e.base+addr 117,i117) :: (e.base+addr 120,i120) ::
      (e.base+addr 124,i124) :: (e.base+addr 128,again) :: path e a (i+1) n)
      (⟨false,addr (atIndex a i+16),8⟩ :: ⟨false,addr (a.root+16),8⟩ :: ⟨false,addr (atIndex a i+24),8⟩ ::
      ⟨false,addr (a.root+24),8⟩ :: ⟨false,addr (atIndex a i+56),8⟩ :: ⟨false,addr (atIndex a i+32),8⟩ ::
      items e a (i+1) n) := by
  obtain ⟨s38,eq34⟩ : ∃ b, b = step i34 s34 := ⟨_,rfl⟩
  obtain ⟨H38,set34,keep34⟩ := i34Write H34 eq34
  have ptr34 : s34.regs.get .rdi + addr 16 = addr (atIndex a i+16) := by
    rw [row,← BitVec.ofNat_add]
  have read34 : s34.mem.readSize .q (s34.regs.get .rdi + addr 16) = addr (u64At m (atIndex a i+16)) := by
    rw [ptr34,H34.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+16) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs34 : accessOf i34 s34 = [⟨false,addr (atIndex a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i34,Ea.addr,Ea.offset]
    simpa [addr] using ptr34
  have val34 : s38.regs.get .r8 = addr (u64At m (atIndex a i+16)) := by
    rw [set34,read34]
    <;> rfl
  obtain ⟨s42,eq38⟩ : ∃ b, b = step i38 s38 := ⟨_,rfl⟩
  obtain ⟨H42,set38,keep38⟩ := i38Write H38 eq38
  have ptr38 : s38.regs.get .rsi + addr 16 = addr (a.root+16) := by
    rw [rootPtr ha H38,← BitVec.ofNat_add]
  have read38 : s38.mem.readSize .q (s38.regs.get .rsi + addr 16) = addr (u64At m (a.root+16)) := by
    rw [ptr38,H38.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+16) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs38 : accessOf i38 s38 = [⟨false,addr (a.root+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i38,Ea.addr,Ea.offset]
    simpa [addr] using ptr38
  have val38 : s42.regs.get .r8 = lane m (atIndex a i + 16) (a.root+16) := by
    rw [set38,read38,val34]
    <;> rfl
  obtain ⟨s45,eq42⟩ : ∃ b, b = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H45,set42,keep42⟩ := i31Write H42 eq42
  have val42 : s45.regs.get .rcx = ((lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) ||| lane m (atIndex a i+16) (a.root+16)) := by
    rw [set42,keep38 .rcx (by decide),keep34 .rcx (by decide),diff,val38]
    <;> rfl
  obtain ⟨s49,eq45⟩ : ∃ b, b = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H49,set45,keep45⟩ := i45Write H45 eq45
  have ptr45 : s45.regs.get .rdi + addr 24 = addr (atIndex a i+24) := by
    rw [keep42 .rdi (by decide),keep38 .rdi (by decide),keep34 .rdi (by decide),row,← BitVec.ofNat_add]
  have read45 : s45.mem.readSize .q (s45.regs.get .rdi + addr 24) = addr (u64At m (atIndex a i+24)) := by
    rw [ptr45,H45.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+24) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs45 : accessOf i45 s45 = [⟨false,addr (atIndex a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset]
    simpa [addr] using ptr45
  have val45 : s49.regs.get .r8 = addr (u64At m (atIndex a i+24)) := by
    rw [set45,read45]
    <;> rfl
  obtain ⟨s53,eq49⟩ : ∃ b, b = step i49 s49 := ⟨_,rfl⟩
  obtain ⟨H53,set49,keep49⟩ := i49Write H49 eq49
  have ptr49 : s49.regs.get .rsi + addr 24 = addr (a.root+24) := by
    rw [rootPtr ha H49,← BitVec.ofNat_add]
  have read49 : s49.mem.readSize .q (s49.regs.get .rsi + addr 24) = addr (u64At m (a.root+24)) := by
    rw [ptr49,H49.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+24) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs49 : accessOf i49 s49 = [⟨false,addr (a.root+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i49,Ea.addr,Ea.offset]
    simpa [addr] using ptr49
  have val49 : s53.regs.get .r8 = lane m (atIndex a i + 24) (a.root+24) := by
    rw [set49,read49,val45]
    <;> rfl
  obtain ⟨s56,eq53⟩ : ∃ b, b = step i53 s53 := ⟨_,rfl⟩
  obtain ⟨H56,set53,keep53⟩ := i31Write H53 eq53
  have val53 : s56.regs.get .rcx = rootDiff m (atIndex a i) a.root := by
    rw [set53,keep49 .rcx (by decide),keep45 .rcx (by decide),val42,val49]
    <;> rfl
  have tail := scan56 he ha i n lt next s56 H56
    (by rw [keep53 .rax (by decide),keep49 .rax (by decide),keep45 .rax (by decide),keep42 .rax (by decide),keep38 .rax (by decide),keep34 .rax (by decide),ix])
    (by rw [keep53 .rdi (by decide),keep49 .rdi (by decide),keep45 .rdi (by decide),keep42 .rdi (by decide),keep38 .rdi (by decide),keep34 .rdi (by decide),row])
    (by rw [keep53 .r11 (by decide),keep49 .r11 (by decide),keep45 .r11 (by decide),keep42 .r11 (by decide),keep38 .r11 (by decide),keep34 .r11 (by decide),out])
    acc hi (by rw [keep53 .r10 (by decide),keep49 .r10 (by decide),keep45 .r10 (by decide),keep42 .r10 (by decide),keep38 .r10 (by decide),keep34 .r10 (by decide),bits])
    (by rw [keep53 .r9 (by decide),keep49 .r9 (by decide),keep45 .r9 (by decide),keep42 .r9 (by decide),keep38 .r9 (by decide),keep34 .r9 (by decide),high])
    (by rw [val53])
  have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by decide) eq53 rfl rfl rfl (items := []) rfl tail
  have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by decide) eq49 rfl rfl rfl obs49 run53
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by decide) eq45 rfl rfl rfl obs45 run49
  have run42 := prepend ha H42 (loaded ha H42) (op := i42) rfl (by decide) eq42 rfl rfl rfl (items := []) rfl run45
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by decide) eq38 rfl rfl rfl obs38 run42
  have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by decide) eq34 rfl rfl rfl obs34 run38
  exact run34

private theorem scan17 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s17 : Cpu) (H17 : At e s17 17 e.cpu.mem) (ix : s17.regs.get .rax = addr i)
    (row : s17.regs.get .rdi = addr (atIndex a i)) (out : s17.regs.get .r11 = addr a.out)
    (acc hi : Val) (bits : s17.regs.get .r10 = acc) (high : s17.regs.get .r9 = hi) :
    Runs e a s17 (search m a i (n+1) acc hi)
      ((e.base+addr 17,i17) :: (e.base+addr 20,i20) :: (e.base+addr 23,i23) ::
      (e.base+addr 27,i27) :: (e.base+addr 31,i31) :: (e.base+addr 34,i34) ::
      (e.base+addr 38,i38) :: (e.base+addr 42,i42) :: (e.base+addr 45,i45) ::
      (e.base+addr 49,i49) :: (e.base+addr 53,i53) :: (e.base+addr 56,i56) ::
      (e.base+addr 60,i60) :: (e.base+addr 64,i64) :: (e.base+addr 67,i67) ::
      (e.base+addr 71,i71) :: (e.base+addr 78,i78) :: (e.base+addr 82,i82) ::
      (e.base+addr 85,i85) :: (e.base+addr 89,i89) :: (e.base+addr 93,i93) ::
      (e.base+addr 96,i96) :: (e.base+addr 99,i99) :: (e.base+addr 103,i82) ::
      (e.base+addr 106,i85) :: (e.base+addr 110,i89) :: (e.base+addr 114,i93) ::
      (e.base+addr 117,i117) :: (e.base+addr 120,i120) :: (e.base+addr 124,i124) ::
      (e.base+addr 128,again) :: path e a (i+1) n)
      (⟨false,addr (atIndex a i+0),8⟩ :: ⟨false,addr (a.root+0),8⟩ :: ⟨false,addr (atIndex a i+8),8⟩ ::
      ⟨false,addr (a.root+8),8⟩ :: ⟨false,addr (atIndex a i+16),8⟩ :: ⟨false,addr (a.root+16),8⟩ ::
      ⟨false,addr (atIndex a i+24),8⟩ :: ⟨false,addr (a.root+24),8⟩ :: ⟨false,addr (atIndex a i+56),8⟩ ::
      ⟨false,addr (atIndex a i+32),8⟩ :: items e a (i+1) n) := by
  obtain ⟨s20,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H20,set17,keep17⟩ := i17Write H17 eq17
  have ptr17 : s17.regs.get .rdi + addr 0 = addr (atIndex a i+0) := by
    rw [row,← BitVec.ofNat_add]
  have read17 : s17.mem.readSize .q (s17.regs.get .rdi + addr 0) = addr (u64At m (atIndex a i+0)) := by
    rw [ptr17,H17.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+0) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs17 : accessOf i17 s17 = [⟨false,addr (atIndex a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset]
    simpa [addr] using ptr17
  have val17 : s20.regs.get .rcx = addr (u64At m (atIndex a i+0)) := by
    rw [set17,read17]
    <;> rfl
  obtain ⟨s23,eq20⟩ : ∃ b, b = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H23,set20,keep20⟩ := i20Write H20 eq20
  have ptr20 : s20.regs.get .rsi + addr 0 = addr (a.root+0) := by
    rw [rootPtr ha H20,← BitVec.ofNat_add]
  have read20 : s20.mem.readSize .q (s20.regs.get .rsi + addr 0) = addr (u64At m (a.root+0)) := by
    rw [ptr20,H20.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+0) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs20 : accessOf i20 s20 = [⟨false,addr (a.root+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset]
    simpa [addr] using ptr20
  have val20 : s23.regs.get .rcx = lane m (atIndex a i) a.root := by
    rw [set20,read20,val17]
    <;> rfl
  obtain ⟨s27,eq23⟩ : ∃ b, b = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H27,set23,keep23⟩ := i23Write H23 eq23
  have ptr23 : s23.regs.get .rdi + addr 8 = addr (atIndex a i+8) := by
    rw [keep20 .rdi (by decide),keep17 .rdi (by decide),row,← BitVec.ofNat_add]
  have read23 : s23.mem.readSize .q (s23.regs.get .rdi + addr 8) = addr (u64At m (atIndex a i+8)) := by
    rw [ptr23,H23.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (atIndex a i+8) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold atIndex;unfold Args.stride at hfit ⊢;omega)
  have obs23 : accessOf i23 s23 = [⟨false,addr (atIndex a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset]
    simpa [addr] using ptr23
  have val23 : s27.regs.get .r8 = addr (u64At m (atIndex a i+8)) := by
    rw [set23,read23]
    <;> rfl
  obtain ⟨s31,eq27⟩ : ∃ b, b = step i27 s27 := ⟨_,rfl⟩
  obtain ⟨H31,set27,keep27⟩ := i27Write H27 eq27
  have ptr27 : s27.regs.get .rsi + addr 8 = addr (a.root+8) := by
    rw [rootPtr ha H27,← BitVec.ofNat_add]
  have read27 : s27.mem.readSize .q (s27.regs.get .rsi + addr 8) = addr (u64At m (a.root+8)) := by
    rw [ptr27,H27.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.root+8) 8 by
      have := he.rootFit;unfold Fits at this ⊢;omega)
  have obs27 : accessOf i27 s27 = [⟨false,addr (a.root+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset]
    simpa [addr] using ptr27
  have val27 : s31.regs.get .r8 = lane m (atIndex a i + 8) (a.root+8) := by
    rw [set27,read27,val23]
    <;> rfl
  obtain ⟨s34,eq31⟩ : ∃ b, b = step i31 s31 := ⟨_,rfl⟩
  obtain ⟨H34,set31,keep31⟩ := i31Write H31 eq31
  have val31 : s34.regs.get .rcx = (lane m (atIndex a i) a.root ||| lane m (atIndex a i+8) (a.root+8)) := by
    rw [set31,keep27 .rcx (by decide),keep23 .rcx (by decide),val20,val27]
    <;> rfl
  have tail := scan34 he ha i n lt next s34 H34
    (by rw [keep31 .rax (by decide),keep27 .rax (by decide),keep23 .rax (by decide),keep20 .rax (by decide),keep17 .rax (by decide),ix])
    (by rw [keep31 .rdi (by decide),keep27 .rdi (by decide),keep23 .rdi (by decide),keep20 .rdi (by decide),keep17 .rdi (by decide),row])
    (by rw [keep31 .r11 (by decide),keep27 .r11 (by decide),keep23 .r11 (by decide),keep20 .r11 (by decide),keep17 .r11 (by decide),out])
    acc hi (by rw [keep31 .r10 (by decide),keep27 .r10 (by decide),keep23 .r10 (by decide),keep20 .r10 (by decide),keep17 .r10 (by decide),bits])
    (by rw [keep31 .r9 (by decide),keep27 .r9 (by decide),keep23 .r9 (by decide),keep20 .r9 (by decide),keep17 .r9 (by decide),high])
    (by rw [val31])
  have run31 := prepend ha H31 (loaded ha H31) (op := i31) rfl (by decide) eq31 rfl rfl rfl (items := []) rfl tail
  have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by decide) eq27 rfl rfl rfl obs27 run31
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by decide) eq23 rfl rfl rfl obs23 run27
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) rfl (by decide) eq20 rfl rfl rfl obs20 run23
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by decide) eq17 rfl rfl rfl obs17 run20
  exact run17

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s h ix row out acc hi bits high
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_left (by omega : a.count ≤ i)] at T
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (conclude he ha t T (by rw [regs,out]) acc hi (by rw [regs,bits]) (by rw [regs,high]))
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  | succ n ih =>
    intro s h ix row out acc hi bits high
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at T
    have rest := scan17 he ha i n (by omega) (ih (i+1) (by omega)) t T (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,out]) acc hi (by rw [regs,bits]) (by rw [regs,high])
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
    rw [path,items]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,zeroStatus) :: (e.base+addr 5,i5) :: (e.base+addr 8,i8) ::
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
  obtain ⟨s11,eq8⟩ : ∃ b, b = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,set8,keep8⟩ := i8Write H8 eq8
  have tail := loop he ha a.count 0 (Nat.zero_add _) s11 H11
    (by rw [keep8 .rax (by decide),keep5 .rax (by decide),val3];rfl)
    (by rw [keep8 .rdi (by decide),keep5 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),row])
    (by rw [keep8 .r11 (by decide),keep5 .r11 (by decide),keep3 .r11 (by decide),val0]) 0 0
    (by rw [keep8 .r10 (by decide),val5]) set8
  rw [ref_eq he]
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by decide) eq8 rfl rfl rfl (items := []) rfl tail
  have run5 := prepend ha H5 (loaded ha H5) (op := i5) rfl (by decide) eq5 rfl rfl rfl (items := []) rfl run8
  have run3 := prepend ha H3 (loaded ha H3) (op := zeroStatus) rfl (by decide) eq3 rfl rfl rfl (items := []) rfl run5
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) eq0 rfl rfl rfl (items := []) rfl run3
  exact run0

private theorem allowed (e : Env) (m : Memory) (a : Args) (_he : Entry m a)
    (k d : Nat) (fit : d+k ≤ a.count) (x : DataAccess) (h : x ∈ items e a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ j, j+8 ≤ 16 ∧ x = ⟨true,addr (a.out+j),8⟩) ∨
      (∃ j, j+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      (∃ j, j+8 ≤ 200 ∧ x = ⟨false,addr (a.query+j),8⟩) ∨
      ∃ j, j+8 ≤ 32 ∧ x = ⟨false,addr (a.root+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ j, j+8 ≤ 16 ∧ x = ⟨true,addr (a.out+j),8⟩) := by
    simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h
    · exact Or.inr ⟨0,by decide,h⟩
    · exact Or.inr ⟨8,by decide,h⟩
    · exact Or.inl h
  induction k generalizing d with
  | zero =>
    simp only [items,List.mem_cons] at h
    rcases h with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8,by decide,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨184,by decide,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨192,by decide,h⟩)))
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


  rcases allowed e m a he a.count 0 (by omega) x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    change Within a.out 16 _
    simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.outFits (by omega : d+j < 16)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.count*a.stride))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 200)))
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
    (path e a i n).length ≤ 33*n+10 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    simp only [path,List.length_cons]
    have := ih (i+1)
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (pathSize e m a a.count 0))))
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a).1 ∧ HoldsU64 f.mem.read (a.out+8) (ref m a).2 := by
    rw [mem]
    have hf := he.outFits
    unfold Fits at hf
    have hf0 : Fits a.out 8 := by unfold Fits;omega
    have hf8 : Fits (a.out+8) 8 := by unfold Fits;omega
    have l : (ref m a).1 < 2^64 := (refWord m a false).isLt
    have h : (ref m a).2 < 2^64 := (refWord m a true).isLt
    have first : HoldsU64 (partialOut e a (ref m a)).read a.out (ref m a).1 :=
      ⟨l,(readLE_write8 e.cpu.mem a.out (addr (ref m a).1) hf0).trans (Nat.mod_eq_of_lt l)⟩
    have second : NodeRewardEntry.Write (partialOut e a (ref m a)).read (a.out+8) (ref m a).2
        (output e a (ref m a)).read :=
      ⟨⟨h,(readLE_write8 (partialOut e a (ref m a)) (a.out+8) (addr (ref m a).2) hf8).trans (Nat.mod_eq_of_lt h)⟩,writeSize_q_unchanged (partialOut e a (ref m a)) (a.out+8) (addr (ref m a).2) hf8⟩
    exact ⟨second.keep first hf0 (by unfold Apart;omega),second.holds⟩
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeColumnsHeld.ControlTrace machine controlExecution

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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 200 p ∨ Within 0x24000 32 p); unfold Within; omega
      · change ¬Within 0x30000 16 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 16 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeColumnsHeld
