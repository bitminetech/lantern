import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.SortU64
import LanternModels.X86_64.lantern_sort_u64Image
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SortU64

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SortU64 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_sort_u64.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := budget a



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .r9) (.reg .rsi), 3⟩
private def i6 : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 1), 3⟩
private def i9 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private def i12 : Instr := ⟨.jcc .e (9), 2⟩
private def i14 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm (1)), 4⟩
private def i18 : Instr := ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩
private def i21 : Instr := ⟨.jmp (.rel (27)), 2⟩
private def i23 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm (2)), 4⟩
private def i27 : Instr := ⟨.jcc .b (83), 2⟩
private def i29 : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm (1)), 4⟩
private def i33 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i36 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, index := some .rsi, scale := .s8 }), 4⟩
private def i40 : Instr := ⟨.mov .q (.mem { base := some .rdi }) (.reg .rcx), 3⟩
private def i43 : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .rsi, scale := .s8 }) (.reg .rax), 4⟩
private def i47 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
private def i50 : Instr := ⟨.lea .q .rax { base := some .r10, index := some .r10, disp := 1 }, 5⟩
private def i55 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩
private def i58 : Instr := ⟨.jcc .ae (50), 2⟩
private def i60 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, index := some .rax, scale := .s8 }), 4⟩
private def i64 : Instr := ⟨.lea .q .rdx { base := some .rax, disp := 1 }, 4⟩
private def i68 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩
private def i71 : Instr := ⟨.jcc .ae (15), 2⟩
private def i73 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, index := some .rdx, scale := .s8 }), 4⟩
private def i77 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
private def i80 : Instr := ⟨.jcc .be (6), 2⟩
private def i82 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
private def i85 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
private def i88 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, index := some .r10, scale := .s8 }), 4⟩
private def i92 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
private def i95 : Instr := ⟨.jcc .ae (13), 2⟩
private def i97 : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .r10, scale := .s8 }) (.reg .rcx), 4⟩
private def i101 : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .rax, scale := .s8 }) (.reg .r8), 4⟩
private def i105 : Instr := ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩
private def i108 : Instr := ⟨.jmp (.rel (-60)), 2⟩
private def i110 : Instr := ⟨.jmp (.rel (-103)), 2⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48,0x8b,0x36]),
   (3, i3, [0x49,0x89,0xf1]),
   (6, i6, [0x49,0xd1,0xe9]),
   (9, i9, [0x4d,0x85,0xc9]),
   (12, i12, [0x74,0x09]),
   (14, i14, [0x49,0x83,0xe9,0x01]),
   (18, i18, [0x4d,0x89,0xca]),
   (21, i21, [0xeb,0x1b]),
   (23, i23, [0x48,0x83,0xfe,0x02]),
   (27, i27, [0x72,0x53]),
   (29, i29, [0x48,0x83,0xee,0x01]),
   (33, i33, [0x48,0x8b,0x07]),
   (36, i36, [0x48,0x8b,0x0c,0xf7]),
   (40, i40, [0x48,0x89,0x0f]),
   (43, i43, [0x48,0x89,0x04,0xf7]),
   (47, i47, [0x45,0x31,0xd2]),
   (50, i50, [0x4b,0x8d,0x44,0x12,0x01]),
   (55, i55, [0x48,0x39,0xf0]),
   (58, i58, [0x73,0x32]),
   (60, i60, [0x48,0x8b,0x0c,0xc7]),
   (64, i64, [0x48,0x8d,0x50,0x01]),
   (68, i68, [0x48,0x39,0xf2]),
   (71, i71, [0x73,0x0f]),
   (73, i73, [0x4c,0x8b,0x04,0xd7]),
   (77, i77, [0x49,0x39,0xc8]),
   (80, i80, [0x76,0x06]),
   (82, i82, [0x48,0x89,0xd0]),
   (85, i85, [0x4c,0x89,0xc1]),
   (88, i88, [0x4e,0x8b,0x04,0xd7]),
   (92, i92, [0x49,0x39,0xc8]),
   (95, i95, [0x73,0x0d]),
   (97, i97, [0x4a,0x89,0x0c,0xd7]),
   (101, i101, [0x4c,0x89,0x04,0xc7]),
   (105, i105, [0x49,0x89,0xc2]),
   (108, i108, [0xeb,0xc4]),
   (110, i110, [0xeb,0x99]),
   (112, zeroStatus, [0x31,0xc0]),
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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .rdx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .rdx → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hs hd he8 h9 h10 h11 => (regs g hg hc hs hd he8 h9 h10 h11).trans (h.regs g hg hc hs hd he8 h9 h10 h11),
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
    machine.returned e f ∧ Kept m a (sort a.xs) f.mem.read ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem loaded {e : Env} {a : Args} {m : Memory} {mem : Mem} {xs : Values}
    {s : Cpu} {i : Nat} (ha : admitted e m a) (h : At e s i mem)
    (M : Kept m a xs mem.read) : bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory]
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [M.frame _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 115) (ht : t = step op s)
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
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 115)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (M : Kept m a (sort a.xs) mem.read) (zero : s.regs.get .rax = 0) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact (M.frame _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)).trans (ha.2.memory _).symm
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
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,(by dsimp only [f,returnInstr]; rw [mf,p.memory]; exact M),?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (loaded ha p M) p.pc op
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

private theorem zeroStatusWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,zeroStatusStep h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hs hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem atLeast (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem atMost (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem testZero (a : Val) (bit : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q a bit f) = decide (a = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

variable {e : Env} {m : Memory} {a : Args}

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i0Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setReg .q .r9 (s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .rsi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i6Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i6 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = s.regs.get .r9 >>> (1 : Nat) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i6,step_shift_reg_nonzero .shr .q .r9 _ (show Live s from h.live) (by decide)]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ h9 _ _
    cases g <;> first | rfl | exact (h9 rfl).elim
  · simp [Value.writeView,trunc_q,getReg_q,Regs.get_set_same,show Flags.shiftCount .q 1#8 = 1 from rfl]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i9Step {s : Cpu} (h : s.ms = none) :
    X86.step i9 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i9Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i9 s) :
    At e b (i+3) mem ∧ b.flags = Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9) s.undefBit.1 s.flags ∧ b.regs = s.regs := by
  rw [hb,i9Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump12 {s t : Cpu}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 12 mem) (M : Kept m a xs mem.read) (ht : t = step i12 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 23 else 14) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 14 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 23 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨23,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 23 else e.base+addr 14} := by
    rw [ht,i12,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r9) ((1 : Val)) s.flags)).setReg .q .r9 (s.regs.get .r9 - (1 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i14Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 - (1 : Val)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s =
      (s.setReg .q .r10 (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i18Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r9) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i18Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump21 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 21 mem) (M : Kept m a xs mem.read) (ht : t = step i21 s) :
    At e t 50 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (27) = e.base + addr 50 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (27)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨50,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i21,step_jmp_rel (27) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) ((2 : Val)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i23Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+4) mem ∧ b.flags = Flags.sub .q (s.regs.get .rsi) ((2 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i23Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump27 {s t : Cpu}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 27 mem) (M : Kept m a xs mem.read) (ht : t = step i27 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 112 else 29) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 29 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (83) = e.base + addr 112 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (83)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨112,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 112 else e.base+addr 29} := by
    rw [ht,i27,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rsi) ((1 : Val)) s.flags)).setReg .q .rsi (s.regs.get .rsi - (1 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i29Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.regs.get .rsi - (1 : Val)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i33Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rsi * 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i36Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rsi * 8)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i40Step {s : Cpu} (h : s.ms = none) :
    X86.step i40 s =
      (s.writeMem .q (s.regs.get .rdi) (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step, i40, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q,show Scale.s8.toVal = 8 from rfl]
  <;> rfl

private theorem i40Write {s t : Cpu} {i j : Nat} {mem : Mem} {xs : Values}
    (he : Entry m a) (h : At e s i mem) (M : Kept m a xs mem.read)
    (ht : t = step i40 s) (hj : j < a.xs.length) (x : UInt64)
    (loc : s.regs.get .rdi = addr (cell a j)) (value : s.regs.get .rcx = addr x.toNat) :
    At e t (i+3) t.mem ∧ Kept m a (xs.set j x) t.mem.read ∧ t.regs = s.regs := by
  rw [ht,i40Step h.live,loc,value]
  refine ⟨⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩,?_,rfl⟩
  · change s.rip + addr 3 = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change Kept m a _ (s.mem.writeSize .q (addr (cell a j)) (addr x.toNat)).read
    rw [h.memory]
    exact M.put he hj x ((readLE_write8 mem _ _ (cellFit he hj)).trans
      (Nat.mod_eq_of_lt (UInt64.toNat_lt x))) (writeSize_q_unchanged _ _ _ (cellFit he hj))

private theorem i43Step {s : Cpu} (h : s.ms = none) :
    X86.step i43 s =
      (s.writeMem .q (s.regs.get .rdi + s.regs.get .rsi * 8) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step, i43, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q,show Scale.s8.toVal = 8 from rfl]
  <;> rfl

private theorem i43Write {s t : Cpu} {i j : Nat} {mem : Mem} {xs : Values}
    (he : Entry m a) (h : At e s i mem) (M : Kept m a xs mem.read)
    (ht : t = step i43 s) (hj : j < a.xs.length) (x : UInt64)
    (loc : s.regs.get .rdi + s.regs.get .rsi * 8 = addr (cell a j)) (value : s.regs.get .rax = addr x.toNat) :
    At e t (i+4) t.mem ∧ Kept m a (xs.set j x) t.mem.read ∧ t.regs = s.regs := by
  rw [ht,i43Step h.live,loc,value]
  refine ⟨⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩,?_,rfl⟩
  · change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change Kept m a _ (s.mem.writeSize .q (addr (cell a j)) (addr x.toNat)).read
    rw [h.memory]
    exact M.put he hj x ((readLE_write8 mem _ _ (cellFit he hj)).trans
      (Nat.mod_eq_of_lt (UInt64.toNat_lt x))) (writeSize_q_unchanged _ _ _ (cellFit he hj))

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (0) s.undefBit.1 s.flags)).setReg .d .r10 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i47Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (0) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s =
      (s.setReg .q .rax (s.regs.get .r10 + s.regs.get .r10 + addr 1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i50Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.regs.get .r10 + s.regs.get .r10 + addr 1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i50Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i55Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .rsi) s.flags ∧ b.regs = s.regs := by
  rw [hb,i55Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump58 {s t : Cpu}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 58 mem) (M : Kept m a xs mem.read) (ht : t = step i58 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 110 else 60) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 60 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (50) = e.base + addr 110 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (50)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨110,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 110 else e.base+addr 60} := by
    rw [ht,i58,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax * 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i60Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax * 8)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i60Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i64Step {s : Cpu} (h : s.ms = none) :
    X86.step i64 s =
      (s.setReg .q .rdx (s.regs.get .rax + addr 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i64Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rax + addr 1) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i64Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrdx rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i68Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .rdx) (s.regs.get .rsi) s.flags ∧ b.regs = s.regs := by
  rw [hb,i68Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump71 {s t : Cpu}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 71 mem) (M : Kept m a xs mem.read) (ht : t = step i71 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 88 else 73) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 73 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 88 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨88,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 88 else e.base+addr 73} := by
    rw [ht,i71,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rdx * 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i73Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rdx * 8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i73Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i77Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r8) (s.regs.get .rcx) s.flags ∧ b.regs = s.regs := by
  rw [hb,i77Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump80 {s t : Cpu}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 80 mem) (M : Kept m a xs mem.read) (ht : t = step i80 s)
    (taken : Bool) (flag : Cc.eval .be s.flags = taken) :
    At e t (if taken then 88 else 82) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 82 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 88 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨88,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 88 else e.base+addr 82} := by
    rw [ht,i80,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s =
      (s.setReg .q .rax (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i82Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rdx) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step i85 s =
      (s.setReg .q .rcx (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i85Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .r8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i85Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i88Step {s : Cpu} (h : s.ms = none) :
    X86.step i88 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r10 * 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i88Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i88 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r10 * 8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i88Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i92Step {s : Cpu} (h : s.ms = none) :
    X86.step i92 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i92Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i92 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r8) (s.regs.get .rcx) s.flags ∧ b.regs = s.regs := by
  rw [hb,i92Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump95 {s t : Cpu}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 95 mem) (M : Kept m a xs mem.read) (ht : t = step i95 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 110 else 97) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 97 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (13) = e.base + addr 110 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨110,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 110 else e.base+addr 97} := by
    rw [ht,i95,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i97Step {s : Cpu} (h : s.ms = none) :
    X86.step i97 s =
      (s.writeMem .q (s.regs.get .rdi + s.regs.get .r10 * 8) (s.regs.get .rcx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step, i97, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q,show Scale.s8.toVal = 8 from rfl]
  <;> rfl

private theorem i97Write {s t : Cpu} {i j : Nat} {mem : Mem} {xs : Values}
    (he : Entry m a) (h : At e s i mem) (M : Kept m a xs mem.read)
    (ht : t = step i97 s) (hj : j < a.xs.length) (x : UInt64)
    (loc : s.regs.get .rdi + s.regs.get .r10 * 8 = addr (cell a j)) (value : s.regs.get .rcx = addr x.toNat) :
    At e t (i+4) t.mem ∧ Kept m a (xs.set j x) t.mem.read ∧ t.regs = s.regs := by
  rw [ht,i97Step h.live,loc,value]
  refine ⟨⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩,?_,rfl⟩
  · change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change Kept m a _ (s.mem.writeSize .q (addr (cell a j)) (addr x.toNat)).read
    rw [h.memory]
    exact M.put he hj x ((readLE_write8 mem _ _ (cellFit he hj)).trans
      (Nat.mod_eq_of_lt (UInt64.toNat_lt x))) (writeSize_q_unchanged _ _ _ (cellFit he hj))

private theorem i101Step {s : Cpu} (h : s.ms = none) :
    X86.step i101 s =
      (s.writeMem .q (s.regs.get .rdi + s.regs.get .rax * 8) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step, i101, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q,show Scale.s8.toVal = 8 from rfl]
  <;> rfl

private theorem i101Write {s t : Cpu} {i j : Nat} {mem : Mem} {xs : Values}
    (he : Entry m a) (h : At e s i mem) (M : Kept m a xs mem.read)
    (ht : t = step i101 s) (hj : j < a.xs.length) (x : UInt64)
    (loc : s.regs.get .rdi + s.regs.get .rax * 8 = addr (cell a j)) (value : s.regs.get .r8 = addr x.toNat) :
    At e t (i+4) t.mem ∧ Kept m a (xs.set j x) t.mem.read ∧ t.regs = s.regs := by
  rw [ht,i101Step h.live,loc,value]
  refine ⟨⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩,?_,rfl⟩
  · change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change Kept m a _ (s.mem.writeSize .q (addr (cell a j)) (addr x.toNat)).read
    rw [h.memory]
    exact M.put he hj x ((readLE_write8 mem _ _ (cellFit he hj)).trans
      (Nat.mod_eq_of_lt (UInt64.toNat_lt x))) (writeSize_q_unchanged _ _ _ (cellFit he hj))

private theorem i105Step {s : Cpu} (h : s.ms = none) :
    X86.step i105 s =
      (s.setReg .q .r10 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i105Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i105 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .rax) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i105Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hrdx
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump108 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 108 mem) (M : Kept m a xs mem.read) (ht : t = step i108 s) :
    At e t 50 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-60) = e.base + addr 50 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-60)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨50,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i108,step_jmp_rel (-60) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump110 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {mem : Mem} {xs : Values} (ha : admitted e m a) (h : At e s 110 mem) (M : Kept m a xs mem.read) (ht : t = step i110 s) :
    At e t 9 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-103) = e.base + addr 9 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-103)) = true := by
    rw [jump]
    exact ((loaded ha h M).2 ⟨9,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i110,step_jmp_rel (-103) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



def instructions : Array (Nat × Instr) :=
  #[(0,i0),
    (3,i3),
    (6,i6),
    (9,i9),
    (12,i12),
    (14,i14),
    (18,i18),
    (21,i21),
    (23,i23),
    (27,i27),
    (29,i29),
    (33,i33),
    (36,i36),
    (40,i40),
    (43,i43),
    (47,i47),
    (50,i50),
    (55,i55),
    (58,i58),
    (60,i60),
    (64,i64),
    (68,i68),
    (71,i71),
    (73,i73),
    (77,i77),
    (80,i80),
    (82,i82),
    (85,i85),
    (88,i88),
    (92,i92),
    (95,i95),
    (97,i97),
    (101,i101),
    (105,i105),
    (108,i108),
    (110,i110),
    (112,zeroStatus),
    (114,returnInstr)]

def logRow (e : Env) (r : Row) : Val × Instr :=
  let op := instructions[r.1]?.getD (0,returnInstr)
  (e.base+addr op.1,op.2)

def dataRow (a : Args) (r : Row) : List DataAccess :=
  match r.2 with
    | .quiet => []
    | .count => [⟨false,addr a.count,8⟩]
    | .rd i => [⟨false,addr (cell a i),8⟩]
    | .wr i => [⟨true,addr (cell a i),8⟩]

def dataLog (e : Env) (a : Args) (rows : List Row) :=
  rows.flatMap (dataRow a) ++ [⟨false,e.cpu.regs.get .rsp,8⟩]

noncomputable def trace (e : Env) (a : Args) := (schedule a .amd).map (logRow e)
noncomputable def accesses (e : Env) (a : Args) := dataLog e a (schedule a .amd)


private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun xs p rows => match p with
  | .p0 => ∀ (s : Cpu) {mem : Mem}, At e s 0 mem → Kept m a xs mem.read →
      s.mem = e.cpu.mem →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (a.count) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p1 k n => ∀ (s : Cpu) {mem : Mem}, At e s 9 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p2 k n => ∀ (s : Cpu) {mem : Mem}, At e s 14 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k+1) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p3 n => ∀ (s : Cpu) {mem : Mem}, At e s 23 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (0) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p4 n => ∀ (s : Cpu) {mem : Mem}, At e s 29 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n+1) →
      s.regs.get .r9 = addr (0) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p5 k n r => ∀ (s : Cpu) {mem : Mem}, At e s 50 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) → s.regs.get .r10 = addr (r) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p6 k n r l => ∀ (s : Cpu) {mem : Mem}, At e s 60 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) → s.regs.get .r10 = addr (r) →
      s.regs.get .rax = addr (l) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p7 k n r l => ∀ (s : Cpu) {mem : Mem}, At e s 73 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) → s.regs.get .r10 = addr (r) →
      s.regs.get .rax = addr (l) → s.regs.get .rcx = addr (val xs l) →
      s.regs.get .rdx = addr (l+1) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p8 k n r c => ∀ (s : Cpu) {mem : Mem}, At e s 88 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) → s.regs.get .r10 = addr (r) →
      s.regs.get .rax = addr (c) → s.regs.get .rcx = addr (val xs c) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p9 k n r c => ∀ (s : Cpu) {mem : Mem}, At e s 97 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) → s.regs.get .r10 = addr (r) →
      s.regs.get .rax = addr (c) → s.regs.get .rcx = addr (val xs c) →
      s.regs.get .r8 = addr (val xs r) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p10 k n => ∀ (s : Cpu) {mem : Mem}, At e s 110 mem → Kept m a xs mem.read →
      s.regs.get .rdi = addr (a.entries) → s.regs.get .rsi = addr (n) →
      s.regs.get .r9 = addr (k) →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)
  | .p11 => ∀ (s : Cpu) {mem : Mem}, At e s 112 mem → Kept m a xs mem.read →
      Runs e m a s (rows.map (logRow e)) (dataLog e a rows)

private theorem beginRun (ha : admitted e m a) (he : Entry m a)
    {tail : List Row} (rest : (W e m a) a.xs (.p1 (a.xs.length/2) a.xs.length) tail) :
    (W e m a) a.xs (.p0) (beginSort .amd ++ tail) := by
  intro s0 mem0 H0 M0 mem R0_rdi R0_rsi
  have bound := Entry.sizeBound he
  obtain ⟨s1,E1⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  have loc1 : s0.regs.get .rsi = addr (a.count) := by
    rw [R0_rsi]
  have obs1 : accessOf i0 s0 = [⟨false,addr (a.count),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc1
  obtain ⟨H1,D1,K1⟩ := i0Write H0 E1
  have R1_rsi : s1.regs.get .rsi = addr (a.xs.length) := by
    rw [D1,loc1,mem,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.countFit,he.size] <;> rfl
  obtain ⟨s2,E2⟩ : ∃ b, b = step i3 s1 := ⟨_,rfl⟩
  obtain ⟨H2,D2,K2⟩ := i3Write H1 E2
  have R2_r9 : s2.regs.get .r9 = addr (a.xs.length) := by
    rw [D2,R1_rsi] <;> rfl
  obtain ⟨s3,E3⟩ : ∃ b, b = step i6 s2 := ⟨_,rfl⟩
  obtain ⟨H3,D3,K3⟩ := i6Write H2 E3
  have R3_r9 : s3.regs.get .r9 = addr (a.xs.length/2) := by
    rw [D3,R2_r9,half _ (by omega)] <;> rfl
  have run3 := rest s3 H3 M0
    (by rw [K3 .rdi (by decide),K2 .rdi (by decide),K1 .rdi (by decide),R0_rdi])
    (by rw [K3 .rsi (by decide),K2 .rsi (by decide),R1_rsi])
    R3_r9
  have run2 := prepend ha H2 (loaded ha H2 M0) (op := i6) rfl (by decide) E3
    rfl rfl rfl (items := []) rfl run3
  have run1 := prepend ha H1 (loaded ha H1 M0) (op := i3) rfl (by decide) E2
    rfl rfl rfl (items := []) rfl run2
  have run0 := prepend ha H0 (loaded ha H0 M0) (op := i0) rfl (by decide) E1
    rfl rfl rfl obs1 run1
  exact run0

private theorem buildMore (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n : Nat}
    (h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p2 k n) tail) :
    (W e m a) xs (.p1 (k+1) n) (testBuild .amd ++ tail) := by
  intro s3 mem0 H3 M3 R3_rdi R3_rsi R3_r9
  have bound := Entry.sizeBound he
  obtain ⟨s4,E4⟩ : ∃ b, b = step i9 s3 := ⟨_,rfl⟩
  obtain ⟨H4,D4,K4⟩ := i9Write H3 E4
  have C4 : s4.flags = Flags.logic .q (addr (k+1)) s3.undefBit.1 s3.flags := by
    rw [D4,R3_r9,BitVec.and_self]
  obtain ⟨s5,E5⟩ : ∃ b, b = step i12 s4 := ⟨_,rfl⟩
  have B4 : Cc.eval .e s4.flags = false := by
    rw [C4,testZero,show (0 : Val) = addr 0 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (k+1) < 2^64), addrVal (by omega : (0) < 2^64)] <;> omega
  obtain ⟨H5,K5,_⟩ := jump12 ha H4 M3 E5 false B4
  have run5 := rest s5 H5 M3
    (by rw [K5,K4,R3_rdi])
    (by rw [K5,K4,R3_rsi])
    (by rw [K5,K4,R3_r9])
  have run4 := prepend ha H4 (loaded ha H4 M3) (op := i12) rfl (by decide) E5
    rfl rfl rfl (items := []) rfl run5
  have run3 := prepend ha H3 (loaded ha H3 M3) (op := i9) rfl (by decide) E4
    rfl rfl rfl (items := []) rfl run4
  exact run3

private theorem buildDone (ha : admitted e m a) (_he : Entry m a) {xs : Values} {n : Nat}
    {tail : List Row} (rest : (W e m a) xs (.p3 n) tail) :
    (W e m a) xs (.p1 0 n) (testBuild .amd ++ tail) := by
  intro s3 mem0 H3 M3 R3_rdi R3_rsi R3_r9
  obtain ⟨s4,E4⟩ : ∃ b, b = step i9 s3 := ⟨_,rfl⟩
  obtain ⟨H4,D4,K4⟩ := i9Write H3 E4
  have C4 : s4.flags = Flags.logic .q (addr (0)) s3.undefBit.1 s3.flags := by
    rw [D4,R3_r9,BitVec.and_self]
  obtain ⟨s5,E5⟩ : ∃ b, b = step i12 s4 := ⟨_,rfl⟩
  have B4 : Cc.eval .e s4.flags = true := by
    rw [C4,testZero,show (0 : Val) = addr 0 from rfl]
    decide
  obtain ⟨H5,K5,_⟩ := jump12 ha H4 M3 E5 true B4
  have run5 := rest s5 H5 M3
    (by rw [K5,K4,R3_rdi])
    (by rw [K5,K4,R3_rsi])
    (by rw [K5,K4,R3_r9])
  have run4 := prepend ha H4 (loaded ha H4 M3) (op := i12) rfl (by decide) E5
    rfl rfl rfl (items := []) rfl run5
  have run3 := prepend ha H3 (loaded ha H3 M3) (op := i9) rfl (by decide) E4
    rfl rfl rfl (items := []) rfl run4
  exact run3

private theorem decStart (ha : admitted e m a) (_he : Entry m a) {xs : Values} {k n : Nat}
    (_h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p5 k n k) tail) :
    (W e m a) xs (.p2 k n) (startBuild .amd ++ tail) := by
  intro s5 mem0 H5 M5 R5_rdi R5_rsi R5_r9
  obtain ⟨s6,E6⟩ : ∃ b, b = step i14 s5 := ⟨_,rfl⟩
  obtain ⟨H6,D6,K6⟩ := i14Write H5 E6
  have R6_r9 : s6.regs.get .r9 = addr (k) := by
    rw [D6,R5_r9,pred] <;> rfl
  obtain ⟨s7,E7⟩ : ∃ b, b = step i18 s6 := ⟨_,rfl⟩
  obtain ⟨H7,D7,K7⟩ := i18Write H6 E7
  have R7_r10 : s7.regs.get .r10 = addr (k) := by
    rw [D7,R6_r9] <;> rfl
  obtain ⟨s8,E8⟩ : ∃ b, b = step i21 s7 := ⟨_,rfl⟩
  obtain ⟨H8,K8⟩ := jump21 ha H7 M5 E8
  have run8 := rest s8 H8 M5
    (by rw [K8,K7 .rdi (by decide),K6 .rdi (by decide),R5_rdi])
    (by rw [K8,K7 .rsi (by decide),K6 .rsi (by decide),R5_rsi])
    (by rw [K8,K7 .r9 (by decide),R6_r9])
    (by rw [K8,R7_r10])
  have run7 := prepend ha H7 (loaded ha H7 M5) (op := i21) rfl (by decide) E8
    rfl rfl rfl (items := []) rfl run8
  have run6 := prepend ha H6 (loaded ha H6 M5) (op := i18) rfl (by decide) E7
    rfl rfl rfl (items := []) rfl run7
  have run5 := prepend ha H5 (loaded ha H5 M5) (op := i14) rfl (by decide) E6
    rfl rfl rfl (items := []) rfl run6
  exact run5

private theorem small (ha : admitted e m a) (_he : Entry m a) {xs : Values} {n : Nat}
    (h0 : n < 2)
    {tail : List Row} (rest : (W e m a) xs (.p11) tail) :
    (W e m a) xs (.p3 n) (testEnd .amd ++ tail) := by
  intro s8 mem0 H8 M8 R8_rdi R8_rsi R8_r9
  obtain ⟨s9,E9⟩ : ∃ b, b = step i23 s8 := ⟨_,rfl⟩
  obtain ⟨H9,D9,K9⟩ := i23Write H8 E9
  have C9 : s9.flags = Flags.sub .q (addr (n)) (addr (2)) s8.flags := by
    rw [D9,R8_rsi] <;> rfl
  obtain ⟨s10,E10⟩ : ∃ b, b = step i27 s9 := ⟨_,rfl⟩
  have B9 : Cc.eval .b s9.flags = true := by
    rw [C9,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (n) < 2^64), addrVal (by omega : (2) < 2^64)] <;> omega
  obtain ⟨H10,K10,_⟩ := jump27 ha H9 M8 E10 true B9
  have run10 := rest s10 H10 M8
  have run9 := prepend ha H9 (loaded ha H9 M8) (op := i27) rfl (by decide) E10
    rfl rfl rfl (items := []) rfl run10
  have run8 := prepend ha H8 (loaded ha H8 M8) (op := i23) rfl (by decide) E9
    rfl rfl rfl (items := []) rfl run9
  exact run8

private theorem unsorted (ha : admitted e m a) (he : Entry m a) {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : (W e m a) xs (.p4 n) tail) :
    (W e m a) xs (.p3 (n+1)) (testEnd .amd ++ tail) := by
  intro s8 mem0 H8 M8 R8_rdi R8_rsi R8_r9
  have bound := Entry.sizeBound he
  obtain ⟨s9,E9⟩ : ∃ b, b = step i23 s8 := ⟨_,rfl⟩
  obtain ⟨H9,D9,K9⟩ := i23Write H8 E9
  have C9 : s9.flags = Flags.sub .q (addr (n+1)) (addr (2)) s8.flags := by
    rw [D9,R8_rsi] <;> rfl
  obtain ⟨s10,E10⟩ : ∃ b, b = step i27 s9 := ⟨_,rfl⟩
  have B9 : Cc.eval .b s9.flags = false := by
    rw [C9,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (n+1) < 2^64), addrVal (by omega : (2) < 2^64)] <;> omega
  obtain ⟨H10,K10,_⟩ := jump27 ha H9 M8 E10 false B9
  have run10 := rest s10 H10 M8
    (by rw [K10,K9,R8_rdi])
    (by rw [K10,K9,R8_rsi])
    (by rw [K10,K9,R8_r9])
  have run9 := prepend ha H9 (loaded ha H9 M8) (op := i27) rfl (by decide) E10
    rfl rfl rfl (items := []) rfl run10
  have run8 := prepend ha H8 (loaded ha H8 M8) (op := i23) rfl (by decide) E9
    rfl rfl rfl (items := []) rfl run9
  exact run8

private theorem removeMax (ha : admitted e m a) (he : Entry m a) {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : (W e m a) (exchange xs 0 n) (.p5 0 n 0) tail) :
    (W e m a) xs (.p4 n) (pull n .amd ++ tail) := by
  intro s10 mem0 H10 M10 R10_rdi R10_rsi R10_r9
  obtain ⟨s11,E11⟩ : ∃ b, b = step i29 s10 := ⟨_,rfl⟩
  obtain ⟨H11,D11,K11⟩ := i29Write H10 E11
  have R11_rsi : s11.regs.get .rsi = addr (n) := by
    rw [D11,R10_rsi,pred] <;> rfl
  obtain ⟨s12,E12⟩ : ∃ b, b = step i33 s11 := ⟨_,rfl⟩
  have fit12 : 0 < a.xs.length := by omega
  have loc12 : s11.regs.get .rdi = addr (cell a 0) := by
    rw [K11 .rdi (by decide),R10_rdi]
    rfl
  have obs12 : accessOf i33 s11 = [⟨false,addr (cell a 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i33,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc12
  obtain ⟨H12,D12,K12⟩ := i33Write H11 E12
  have R12_rax : s12.regs.get .rax = addr (val xs 0) := by
    rw [D12,loc12,H11.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit12),M10.read fit12] <;> rfl
  obtain ⟨s13,E13⟩ : ∃ b, b = step i36 s12 := ⟨_,rfl⟩
  have fit13 : n < a.xs.length := by omega
  have loc13 : s12.regs.get .rdi + s12.regs.get .rsi * 8 = addr (cell a n) := by
    rw [K12 .rdi (by decide),K11 .rdi (by decide),R10_rdi,K12 .rsi (by decide),R11_rsi,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (n)];rfl
  have obs13 : accessOf i36 s12 = [⟨false,addr (cell a n),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc13
  obtain ⟨H13,D13,K13⟩ := i36Write H12 E13
  have R13_rcx : s13.regs.get .rcx = addr (val xs n) := by
    rw [D13,loc13,H12.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit13),M10.read fit13] <;> rfl
  obtain ⟨s14,E14⟩ : ∃ b, b = step i40 s13 := ⟨_,rfl⟩
  have fit14 : 0 < a.xs.length := by omega
  have loc14 : s13.regs.get .rdi = addr (cell a 0) := by
    rw [K13 .rdi (by decide),K12 .rdi (by decide),K11 .rdi (by decide),R10_rdi]
    rfl
  have obs14 : accessOf i40 s13 = [⟨true,addr (cell a 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i40,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc14
  obtain ⟨H14,M14,K14⟩ := i40Write he H13 M10 E14 fit14 (word xs n) loc14 (by rw [R13_rcx]; rfl)
  obtain ⟨s15,E15⟩ : ∃ b, b = step i43 s14 := ⟨_,rfl⟩
  have fit15 : n < a.xs.length := by omega
  have loc15 : s14.regs.get .rdi + s14.regs.get .rsi * 8 = addr (cell a n) := by
    rw [K14,K13 .rdi (by decide),K12 .rdi (by decide),K11 .rdi (by decide),R10_rdi,K13 .rsi (by decide),K12 .rsi (by decide),R11_rsi,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (n)];rfl
  have obs15 : accessOf i43 s14 = [⟨true,addr (cell a n),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i43,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc15
  obtain ⟨H15,M15,K15⟩ := i43Write he H14 M14 E15 fit15 (word xs 0) loc15 (by rw [K14,K13 .rax (by decide),R12_rax]; rfl)
  obtain ⟨s16,E16⟩ : ∃ b, b = step i47 s15 := ⟨_,rfl⟩
  obtain ⟨H16,D16,K16⟩ := i47Write H15 E16
  have R16_r10 : s16.regs.get .r10 = addr (0) := by
    rw [D16] <;> rfl
  have run16 := rest s16 H16 M15
    (by rw [K16 .rdi (by decide),K15,K14,K13 .rdi (by decide),K12 .rdi (by decide),K11 .rdi (by decide),R10_rdi])
    (by rw [K16 .rsi (by decide),K15,K14,K13 .rsi (by decide),K12 .rsi (by decide),R11_rsi])
    (by rw [K16 .r9 (by decide),K15,K14,K13 .r9 (by decide),K12 .r9 (by decide),K11 .r9 (by decide),R10_r9])
    R16_r10
  have run15 := prepend ha H15 (loaded ha H15 M15) (op := i47) rfl (by decide) E16
    rfl rfl rfl (items := []) rfl run16
  have run14 := prepend ha H14 (loaded ha H14 M14) (op := i43) rfl (by decide) E15
    rfl rfl rfl obs15 run15
  have run13 := prepend ha H13 (loaded ha H13 M10) (op := i40) rfl (by decide) E14
    rfl rfl rfl obs14 run14
  have run12 := prepend ha H12 (loaded ha H12 M10) (op := i36) rfl (by decide) E13
    rfl rfl rfl obs13 run13
  have run11 := prepend ha H11 (loaded ha H11 M10) (op := i33) rfl (by decide) E12
    rfl rfl rfl obs12 run12
  have run10 := prepend ha H10 (loaded ha H10 M10) (op := i29) rfl (by decide) E11
    rfl rfl rfl (items := []) rfl run11
  exact run10

private theorem leaf (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : r < n) (h2 : n ≤ 2*r+1)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p5 k n r) (checkChild .amd ++ tail) := by
  intro s16 mem0 H16 M16 R16_rdi R16_rsi R16_r9 R16_r10
  have bound := Entry.sizeBound he
  obtain ⟨s17,E17⟩ : ∃ b, b = step i50 s16 := ⟨_,rfl⟩
  obtain ⟨H17,D17,K17⟩ := i50Write H16 E17
  have R17_rax : s17.regs.get .rax = addr (2*r+1) := by
    rw [D17,R16_r10,← BitVec.ofNat_add,← BitVec.ofNat_add,← Nat.two_mul] <;> rfl
  obtain ⟨s18,E18⟩ : ∃ b, b = step i55 s17 := ⟨_,rfl⟩
  obtain ⟨H18,D18,K18⟩ := i55Write H17 E18
  have C18 : s18.flags = Flags.sub .q (addr (2*r+1)) (addr (n)) s17.flags := by
    rw [D18,R17_rax,K17 .rsi (by decide),R16_rsi] <;> rfl
  obtain ⟨s19,E19⟩ : ∃ b, b = step i58 s18 := ⟨_,rfl⟩
  have B18 : Cc.eval .ae s18.flags = true := by
    rw [C18,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (2*r+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨H19,K19,_⟩ := jump58 ha H18 M16 E19 true B18
  have run19 := rest s19 H19 M16
    (by rw [K19,K18,K17 .rdi (by decide),R16_rdi])
    (by rw [K19,K18,K17 .rsi (by decide),R16_rsi])
    (by rw [K19,K18,K17 .r9 (by decide),R16_r9])
  have run18 := prepend ha H18 (loaded ha H18 M16) (op := i58) rfl (by decide) E19
    rfl rfl rfl (items := []) rfl run19
  have run17 := prepend ha H17 (loaded ha H17 M16) (op := i55) rfl (by decide) E18
    rfl rfl rfl (items := []) rfl run18
  have run16 := prepend ha H16 (loaded ha H16 M16) (op := i50) rfl (by decide) E17
    rfl rfl rfl (items := []) rfl run17
  exact run16

private theorem hasLeft (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : 2*r+1 < n)
    {tail : List Row} (rest : (W e m a) xs (.p6 k n r (2*r+1)) tail) :
    (W e m a) xs (.p5 k n r) (checkChild .amd ++ tail) := by
  intro s16 mem0 H16 M16 R16_rdi R16_rsi R16_r9 R16_r10
  have bound := Entry.sizeBound he
  obtain ⟨s17,E17⟩ : ∃ b, b = step i50 s16 := ⟨_,rfl⟩
  obtain ⟨H17,D17,K17⟩ := i50Write H16 E17
  have R17_rax : s17.regs.get .rax = addr (2*r+1) := by
    rw [D17,R16_r10,← BitVec.ofNat_add,← BitVec.ofNat_add,← Nat.two_mul] <;> rfl
  obtain ⟨s18,E18⟩ : ∃ b, b = step i55 s17 := ⟨_,rfl⟩
  obtain ⟨H18,D18,K18⟩ := i55Write H17 E18
  have C18 : s18.flags = Flags.sub .q (addr (2*r+1)) (addr (n)) s17.flags := by
    rw [D18,R17_rax,K17 .rsi (by decide),R16_rsi] <;> rfl
  obtain ⟨s19,E19⟩ : ∃ b, b = step i58 s18 := ⟨_,rfl⟩
  have B18 : Cc.eval .ae s18.flags = false := by
    rw [C18,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (2*r+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨H19,K19,_⟩ := jump58 ha H18 M16 E19 false B18
  have run19 := rest s19 H19 M16
    (by rw [K19,K18,K17 .rdi (by decide),R16_rdi])
    (by rw [K19,K18,K17 .rsi (by decide),R16_rsi])
    (by rw [K19,K18,K17 .r9 (by decide),R16_r9])
    (by rw [K19,K18,K17 .r10 (by decide),R16_r10])
    (by rw [K19,K18,R17_rax])
  have run18 := prepend ha H18 (loaded ha H18 M16) (op := i58) rfl (by decide) E19
    rfl rfl rfl (items := []) rfl run19
  have run17 := prepend ha H17 (loaded ha H17 M16) (op := i55) rfl (by decide) E18
    rfl rfl rfl (items := []) rfl run18
  have run16 := prepend ha H16 (loaded ha H16 M16) (op := i50) rfl (by decide) E17
    rfl rfl rfl (items := []) rfl run17
  exact run16

private theorem onlyLeft (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l < n) (h2 : n ≤ l+1)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p6 k n r l) (loadLeft l .amd ++ tail) := by
  intro s19 mem0 H19 M19 R19_rdi R19_rsi R19_r9 R19_r10 R19_rax
  have bound := Entry.sizeBound he
  obtain ⟨s20,E20⟩ : ∃ b, b = step i60 s19 := ⟨_,rfl⟩
  have fit20 : l < a.xs.length := by omega
  have loc20 : s19.regs.get .rdi + s19.regs.get .rax * 8 = addr (cell a l) := by
    rw [R19_rdi,R19_rax,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (l)];rfl
  have obs20 : accessOf i60 s19 = [⟨false,addr (cell a l),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc20
  obtain ⟨H20,D20,K20⟩ := i60Write H19 E20
  have R20_rcx : s20.regs.get .rcx = addr (val xs l) := by
    rw [D20,loc20,H19.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit20),M19.read fit20] <;> rfl
  obtain ⟨s21,E21⟩ : ∃ b, b = step i64 s20 := ⟨_,rfl⟩
  obtain ⟨H21,D21,K21⟩ := i64Write H20 E21
  have R21_rdx : s21.regs.get .rdx = addr (l+1) := by
    rw [D21,K20 .rax (by decide),R19_rax,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s22,E22⟩ : ∃ b, b = step i68 s21 := ⟨_,rfl⟩
  obtain ⟨H22,D22,K22⟩ := i68Write H21 E22
  have C22 : s22.flags = Flags.sub .q (addr (l+1)) (addr (n)) s21.flags := by
    rw [D22,R21_rdx,K21 .rsi (by decide),K20 .rsi (by decide),R19_rsi] <;> rfl
  obtain ⟨s23,E23⟩ : ∃ b, b = step i71 s22 := ⟨_,rfl⟩
  have B22 : Cc.eval .ae s22.flags = true := by
    rw [C22,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (l+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨H23,K23,_⟩ := jump71 ha H22 M19 E23 true B22
  have run23 := rest s23 H23 M19
    (by rw [K23,K22,K21 .rdi (by decide),K20 .rdi (by decide),R19_rdi])
    (by rw [K23,K22,K21 .rsi (by decide),K20 .rsi (by decide),R19_rsi])
    (by rw [K23,K22,K21 .r9 (by decide),K20 .r9 (by decide),R19_r9])
    (by rw [K23,K22,K21 .r10 (by decide),K20 .r10 (by decide),R19_r10])
    (by rw [K23,K22,K21 .rax (by decide),K20 .rax (by decide),R19_rax])
    (by rw [K23,K22,K21 .rcx (by decide),R20_rcx])
  have run22 := prepend ha H22 (loaded ha H22 M19) (op := i71) rfl (by decide) E23
    rfl rfl rfl (items := []) rfl run23
  have run21 := prepend ha H21 (loaded ha H21 M19) (op := i68) rfl (by decide) E22
    rfl rfl rfl (items := []) rfl run22
  have run20 := prepend ha H20 (loaded ha H20 M19) (op := i64) rfl (by decide) E21
    rfl rfl rfl (items := []) rfl run21
  have run19 := prepend ha H19 (loaded ha H19 M19) (op := i60) rfl (by decide) E20
    rfl rfl rfl obs20 run20
  exact run19

private theorem both (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l+1 < n)
    {tail : List Row} (rest : (W e m a) xs (.p7 k n r l) tail) :
    (W e m a) xs (.p6 k n r l) (loadLeft l .amd ++ tail) := by
  intro s19 mem0 H19 M19 R19_rdi R19_rsi R19_r9 R19_r10 R19_rax
  have bound := Entry.sizeBound he
  obtain ⟨s20,E20⟩ : ∃ b, b = step i60 s19 := ⟨_,rfl⟩
  have fit20 : l < a.xs.length := by omega
  have loc20 : s19.regs.get .rdi + s19.regs.get .rax * 8 = addr (cell a l) := by
    rw [R19_rdi,R19_rax,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (l)];rfl
  have obs20 : accessOf i60 s19 = [⟨false,addr (cell a l),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc20
  obtain ⟨H20,D20,K20⟩ := i60Write H19 E20
  have R20_rcx : s20.regs.get .rcx = addr (val xs l) := by
    rw [D20,loc20,H19.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit20),M19.read fit20] <;> rfl
  obtain ⟨s21,E21⟩ : ∃ b, b = step i64 s20 := ⟨_,rfl⟩
  obtain ⟨H21,D21,K21⟩ := i64Write H20 E21
  have R21_rdx : s21.regs.get .rdx = addr (l+1) := by
    rw [D21,K20 .rax (by decide),R19_rax,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s22,E22⟩ : ∃ b, b = step i68 s21 := ⟨_,rfl⟩
  obtain ⟨H22,D22,K22⟩ := i68Write H21 E22
  have C22 : s22.flags = Flags.sub .q (addr (l+1)) (addr (n)) s21.flags := by
    rw [D22,R21_rdx,K21 .rsi (by decide),K20 .rsi (by decide),R19_rsi] <;> rfl
  obtain ⟨s23,E23⟩ : ∃ b, b = step i71 s22 := ⟨_,rfl⟩
  have B22 : Cc.eval .ae s22.flags = false := by
    rw [C22,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (l+1) < 2^64), addrVal (by omega : (n) < 2^64)] <;> omega
  obtain ⟨H23,K23,_⟩ := jump71 ha H22 M19 E23 false B22
  have run23 := rest s23 H23 M19
    (by rw [K23,K22,K21 .rdi (by decide),K20 .rdi (by decide),R19_rdi])
    (by rw [K23,K22,K21 .rsi (by decide),K20 .rsi (by decide),R19_rsi])
    (by rw [K23,K22,K21 .r9 (by decide),K20 .r9 (by decide),R19_r9])
    (by rw [K23,K22,K21 .r10 (by decide),K20 .r10 (by decide),R19_r10])
    (by rw [K23,K22,K21 .rax (by decide),K20 .rax (by decide),R19_rax])
    (by rw [K23,K22,K21 .rcx (by decide),R20_rcx])
    (by rw [K23,K22,R21_rdx])
  have run22 := prepend ha H22 (loaded ha H22 M19) (op := i71) rfl (by decide) E23
    rfl rfl rfl (items := []) rfl run23
  have run21 := prepend ha H21 (loaded ha H21 M19) (op := i68) rfl (by decide) E22
    rfl rfl rfl (items := []) rfl run22
  have run20 := prepend ha H20 (loaded ha H20 M19) (op := i64) rfl (by decide) E21
    rfl rfl rfl (items := []) rfl run21
  have run19 := prepend ha H19 (loaded ha H19 M19) (op := i60) rfl (by decide) E20
    rfl rfl rfl obs20 run20
  exact run19

private theorem larger (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : val xs l < val xs (l+1))
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r (l+1)) tail) :
    (W e m a) xs (.p7 k n r l) (loadRight l .amd ++ tail) := by
  intro s23 mem0 H23 M23 R23_rdi R23_rsi R23_r9 R23_r10 R23_rax R23_rcx R23_rdx
  obtain ⟨s24,E24⟩ : ∃ b, b = step i73 s23 := ⟨_,rfl⟩
  have fit24 : (l+1) < a.xs.length := by omega
  have loc24 : s23.regs.get .rdi + s23.regs.get .rdx * 8 = addr (cell a (l+1)) := by
    rw [R23_rdi,R23_rdx,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm ((l+1))];rfl
  have obs24 : accessOf i73 s23 = [⟨false,addr (cell a (l+1)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc24
  obtain ⟨H24,D24,K24⟩ := i73Write H23 E24
  have R24_r8 : s24.regs.get .r8 = addr (val xs (l+1)) := by
    rw [D24,loc24,H23.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit24),M23.read fit24] <;> rfl
  obtain ⟨s25,E25⟩ : ∃ b, b = step i77 s24 := ⟨_,rfl⟩
  obtain ⟨H25,D25,K25⟩ := i77Write H24 E25
  have C25 : s25.flags = Flags.sub .q (addr (val xs (l+1))) (addr (val xs l)) s24.flags := by
    rw [D25,R24_r8,K24 .rcx (by decide),R23_rcx] <;> rfl
  obtain ⟨s26,E26⟩ : ∃ b, b = step i80 s25 := ⟨_,rfl⟩
  have B25 : Cc.eval .be s25.flags = false := by
    rw [C25,atMost]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (val_lt xs (l+1)), addrVal (val_lt xs l)] <;> omega
  obtain ⟨H26,K26,_⟩ := jump80 ha H25 M23 E26 false B25
  obtain ⟨s27,E27⟩ : ∃ b, b = step i82 s26 := ⟨_,rfl⟩
  obtain ⟨H27,D27,K27⟩ := i82Write H26 E27
  have R27_rax : s27.regs.get .rax = addr (l+1) := by
    rw [D27,K26,K25,K24 .rdx (by decide),R23_rdx] <;> rfl
  obtain ⟨s28,E28⟩ : ∃ b, b = step i85 s27 := ⟨_,rfl⟩
  obtain ⟨H28,D28,K28⟩ := i85Write H27 E28
  have R28_rcx : s28.regs.get .rcx = addr (val xs (l+1)) := by
    rw [D28,K27 .r8 (by decide),K26,K25,R24_r8] <;> rfl
  have run28 := rest s28 H28 M23
    (by rw [K28 .rdi (by decide),K27 .rdi (by decide),K26,K25,K24 .rdi (by decide),R23_rdi])
    (by rw [K28 .rsi (by decide),K27 .rsi (by decide),K26,K25,K24 .rsi (by decide),R23_rsi])
    (by rw [K28 .r9 (by decide),K27 .r9 (by decide),K26,K25,K24 .r9 (by decide),R23_r9])
    (by rw [K28 .r10 (by decide),K27 .r10 (by decide),K26,K25,K24 .r10 (by decide),R23_r10])
    (by rw [K28 .rax (by decide),R27_rax])
    R28_rcx
  have run27 := prepend ha H27 (loaded ha H27 M23) (op := i85) rfl (by decide) E28
    rfl rfl rfl (items := []) rfl run28
  have run26 := prepend ha H26 (loaded ha H26 M23) (op := i82) rfl (by decide) E27
    rfl rfl rfl (items := []) rfl run27
  have run25 := prepend ha H25 (loaded ha H25 M23) (op := i80) rfl (by decide) E26
    rfl rfl rfl (items := []) rfl run26
  have run24 := prepend ha H24 (loaded ha H24 M23) (op := i77) rfl (by decide) E25
    rfl rfl rfl (items := []) rfl run25
  have run23 := prepend ha H23 (loaded ha H23 M23) (op := i73) rfl (by decide) E24
    rfl rfl rfl obs24 run24
  exact run23

private theorem smaller (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : val xs (l+1) ≤ val xs l)
    {tail : List Row} (rest : (W e m a) xs (.p8 k n r l) tail) :
    (W e m a) xs (.p7 k n r l) (loadRightLow l .amd ++ tail) := by
  intro s23 mem0 H23 M23 R23_rdi R23_rsi R23_r9 R23_r10 R23_rax R23_rcx R23_rdx
  obtain ⟨s24,E24⟩ : ∃ b, b = step i73 s23 := ⟨_,rfl⟩
  have fit24 : (l+1) < a.xs.length := by omega
  have loc24 : s23.regs.get .rdi + s23.regs.get .rdx * 8 = addr (cell a (l+1)) := by
    rw [R23_rdi,R23_rdx,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm ((l+1))];rfl
  have obs24 : accessOf i73 s23 = [⟨false,addr (cell a (l+1)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc24
  obtain ⟨H24,D24,K24⟩ := i73Write H23 E24
  have R24_r8 : s24.regs.get .r8 = addr (val xs (l+1)) := by
    rw [D24,loc24,H23.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit24),M23.read fit24] <;> rfl
  obtain ⟨s25,E25⟩ : ∃ b, b = step i77 s24 := ⟨_,rfl⟩
  obtain ⟨H25,D25,K25⟩ := i77Write H24 E25
  have C25 : s25.flags = Flags.sub .q (addr (val xs (l+1))) (addr (val xs l)) s24.flags := by
    rw [D25,R24_r8,K24 .rcx (by decide),R23_rcx] <;> rfl
  obtain ⟨s26,E26⟩ : ∃ b, b = step i80 s25 := ⟨_,rfl⟩
  have B25 : Cc.eval .be s25.flags = true := by
    rw [C25,atMost]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (val_lt xs (l+1)), addrVal (val_lt xs l)] <;> omega
  obtain ⟨H26,K26,_⟩ := jump80 ha H25 M23 E26 true B25
  have run26 := rest s26 H26 M23
    (by rw [K26,K25,K24 .rdi (by decide),R23_rdi])
    (by rw [K26,K25,K24 .rsi (by decide),R23_rsi])
    (by rw [K26,K25,K24 .r9 (by decide),R23_r9])
    (by rw [K26,K25,K24 .r10 (by decide),R23_r10])
    (by rw [K26,K25,K24 .rax (by decide),R23_rax])
    (by rw [K26,K25,K24 .rcx (by decide),R23_rcx])
  have run25 := prepend ha H25 (loaded ha H25 M23) (op := i80) rfl (by decide) E26
    rfl rfl rfl (items := []) rfl run26
  have run24 := prepend ha H24 (loaded ha H24 M23) (op := i77) rfl (by decide) E25
    rfl rfl rfl (items := []) rfl run25
  have run23 := prepend ha H23 (loaded ha H23 M23) (op := i73) rfl (by decide) E24
    rfl rfl rfl obs24 run24
  exact run23

private theorem inOrder (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : val xs c ≤ val xs r)
    {tail : List Row} (rest : (W e m a) xs (.p10 k n) tail) :
    (W e m a) xs (.p8 k n r c) (testRoot r .amd ++ tail) := by
  intro s28 mem0 H28 M28 R28_rdi R28_rsi R28_r9 R28_r10 R28_rax R28_rcx
  obtain ⟨s29,E29⟩ : ∃ b, b = step i88 s28 := ⟨_,rfl⟩
  have fit29 : r < a.xs.length := by omega
  have loc29 : s28.regs.get .rdi + s28.regs.get .r10 * 8 = addr (cell a r) := by
    rw [R28_rdi,R28_r10,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (r)];rfl
  have obs29 : accessOf i88 s28 = [⟨false,addr (cell a r),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i88,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc29
  obtain ⟨H29,D29,K29⟩ := i88Write H28 E29
  have R29_r8 : s29.regs.get .r8 = addr (val xs r) := by
    rw [D29,loc29,H28.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit29),M28.read fit29] <;> rfl
  obtain ⟨s30,E30⟩ : ∃ b, b = step i92 s29 := ⟨_,rfl⟩
  obtain ⟨H30,D30,K30⟩ := i92Write H29 E30
  have C30 : s30.flags = Flags.sub .q (addr (val xs r)) (addr (val xs c)) s29.flags := by
    rw [D30,R29_r8,K29 .rcx (by decide),R28_rcx] <;> rfl
  obtain ⟨s31,E31⟩ : ∃ b, b = step i95 s30 := ⟨_,rfl⟩
  have B30 : Cc.eval .ae s30.flags = true := by
    rw [C30,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (val_lt xs r), addrVal (val_lt xs c)] <;> omega
  obtain ⟨H31,K31,_⟩ := jump95 ha H30 M28 E31 true B30
  have run31 := rest s31 H31 M28
    (by rw [K31,K30,K29 .rdi (by decide),R28_rdi])
    (by rw [K31,K30,K29 .rsi (by decide),R28_rsi])
    (by rw [K31,K30,K29 .r9 (by decide),R28_r9])
  have run30 := prepend ha H30 (loaded ha H30 M28) (op := i95) rfl (by decide) E31
    rfl rfl rfl (items := []) rfl run31
  have run29 := prepend ha H29 (loaded ha H29 M28) (op := i92) rfl (by decide) E30
    rfl rfl rfl (items := []) rfl run30
  have run28 := prepend ha H28 (loaded ha H28 M28) (op := i88) rfl (by decide) E29
    rfl rfl rfl obs29 run29
  exact run28

private theorem needsSwap (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : val xs r < val xs c)
    {tail : List Row} (rest : (W e m a) xs (.p9 k n r c) tail) :
    (W e m a) xs (.p8 k n r c) (testRoot r .amd ++ tail) := by
  intro s28 mem0 H28 M28 R28_rdi R28_rsi R28_r9 R28_r10 R28_rax R28_rcx
  obtain ⟨s29,E29⟩ : ∃ b, b = step i88 s28 := ⟨_,rfl⟩
  have fit29 : r < a.xs.length := by omega
  have loc29 : s28.regs.get .rdi + s28.regs.get .r10 * 8 = addr (cell a r) := by
    rw [R28_rdi,R28_r10,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (r)];rfl
  have obs29 : accessOf i88 s28 = [⟨false,addr (cell a r),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i88,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc29
  obtain ⟨H29,D29,K29⟩ := i88Write H28 E29
  have R29_r8 : s29.regs.get .r8 = addr (val xs r) := by
    rw [D29,loc29,H28.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cellFit he fit29),M28.read fit29] <;> rfl
  obtain ⟨s30,E30⟩ : ∃ b, b = step i92 s29 := ⟨_,rfl⟩
  obtain ⟨H30,D30,K30⟩ := i92Write H29 E30
  have C30 : s30.flags = Flags.sub .q (addr (val xs r)) (addr (val xs c)) s29.flags := by
    rw [D30,R29_r8,K29 .rcx (by decide),R28_rcx] <;> rfl
  obtain ⟨s31,E31⟩ : ∃ b, b = step i95 s30 := ⟨_,rfl⟩
  have B30 : Cc.eval .ae s30.flags = false := by
    rw [C30,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.false_eq_true,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (val_lt xs r), addrVal (val_lt xs c)] <;> omega
  obtain ⟨H31,K31,_⟩ := jump95 ha H30 M28 E31 false B30
  have run31 := rest s31 H31 M28
    (by rw [K31,K30,K29 .rdi (by decide),R28_rdi])
    (by rw [K31,K30,K29 .rsi (by decide),R28_rsi])
    (by rw [K31,K30,K29 .r9 (by decide),R28_r9])
    (by rw [K31,K30,K29 .r10 (by decide),R28_r10])
    (by rw [K31,K30,K29 .rax (by decide),R28_rax])
    (by rw [K31,K30,K29 .rcx (by decide),R28_rcx])
    (by rw [K31,K30,R29_r8])
  have run30 := prepend ha H30 (loaded ha H30 M28) (op := i95) rfl (by decide) E31
    rfl rfl rfl (items := []) rfl run31
  have run29 := prepend ha H29 (loaded ha H29 M28) (op := i92) rfl (by decide) E30
    rfl rfl rfl (items := []) rfl run30
  have run28 := prepend ha H28 (loaded ha H28 M28) (op := i88) rfl (by decide) E29
    rfl rfl rfl obs29 run29
  exact run28

private theorem swapDown (ha : admitted e m a) (he : Entry m a) {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : c < a.xs.length)
    {tail : List Row} (rest : (W e m a) (exchange xs r c) (.p5 k n c) tail) :
    (W e m a) xs (.p9 k n r c) (promote r c .amd ++ tail) := by
  intro s31 mem0 H31 M31 R31_rdi R31_rsi R31_r9 R31_r10 R31_rax R31_rcx R31_r8
  obtain ⟨s32,E32⟩ : ∃ b, b = step i97 s31 := ⟨_,rfl⟩
  have fit32 : r < a.xs.length := by omega
  have loc32 : s31.regs.get .rdi + s31.regs.get .r10 * 8 = addr (cell a r) := by
    rw [R31_rdi,R31_r10,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (r)];rfl
  have obs32 : accessOf i97 s31 = [⟨true,addr (cell a r),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i97,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc32
  obtain ⟨H32,M32,K32⟩ := i97Write he H31 M31 E32 fit32 (word xs c) loc32 (by rw [R31_rcx]; rfl)
  obtain ⟨s33,E33⟩ : ∃ b, b = step i101 s32 := ⟨_,rfl⟩
  have fit33 : c < a.xs.length := by omega
  have loc33 : s32.regs.get .rdi + s32.regs.get .rax * 8 = addr (cell a c) := by
    rw [K32,R31_rdi,R31_rax,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rw [Nat.mul_comm (c)];rfl
  have obs33 : accessOf i101 s32 = [⟨true,addr (cell a c),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i101,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc33
  obtain ⟨H33,M33,K33⟩ := i101Write he H32 M32 E33 fit33 (word xs r) loc33 (by rw [K32,R31_r8]; rfl)
  obtain ⟨s34,E34⟩ : ∃ b, b = step i105 s33 := ⟨_,rfl⟩
  obtain ⟨H34,D34,K34⟩ := i105Write H33 E34
  have R34_r10 : s34.regs.get .r10 = addr (c) := by
    rw [D34,K33,K32,R31_rax] <;> rfl
  obtain ⟨s35,E35⟩ : ∃ b, b = step i108 s34 := ⟨_,rfl⟩
  obtain ⟨H35,K35⟩ := jump108 ha H34 M33 E35
  have run35 := rest s35 H35 M33
    (by rw [K35,K34 .rdi (by decide),K33,K32,R31_rdi])
    (by rw [K35,K34 .rsi (by decide),K33,K32,R31_rsi])
    (by rw [K35,K34 .r9 (by decide),K33,K32,R31_r9])
    (by rw [K35,R34_r10])
  have run34 := prepend ha H34 (loaded ha H34 M33) (op := i108) rfl (by decide) E35
    rfl rfl rfl (items := []) rfl run35
  have run33 := prepend ha H33 (loaded ha H33 M33) (op := i105) rfl (by decide) E34
    rfl rfl rfl (items := []) rfl run34
  have run32 := prepend ha H32 (loaded ha H32 M32) (op := i101) rfl (by decide) E33
    rfl rfl rfl obs33 run33
  have run31 := prepend ha H31 (loaded ha H31 M31) (op := i97) rfl (by decide) E32
    rfl rfl rfl obs32 run32
  exact run31

private theorem restart (ha : admitted e m a) (_he : Entry m a) {xs : Values} {k n : Nat}
    {tail : List Row} (rest : (W e m a) xs (.p1 k n) tail) :
    (W e m a) xs (.p10 k n) (again .amd ++ tail) := by
  intro s35 mem0 H35 M35 R35_rdi R35_rsi R35_r9
  obtain ⟨s36,E36⟩ : ∃ b, b = step i110 s35 := ⟨_,rfl⟩
  obtain ⟨H36,K36⟩ := jump110 ha H35 M35 E36
  have run36 := rest s36 H36 M35
    (by rw [K36,R35_rdi])
    (by rw [K36,R35_rsi])
    (by rw [K36,R35_r9])
  have run35 := prepend ha H35 (loaded ha H35 M35) (op := i110) rfl (by decide) E36
    rfl rfl rfl (items := []) rfl run36
  exact run35

private theorem exitSort (ha : admitted e m a) (_he : Entry m a) :
    (W e m a) (sort a.xs) (.p11) (finishSort .amd) := by
  intro s36 mem H36 M36
  obtain ⟨s37,E37⟩ : ∃ b, b = step zeroStatus s36 := ⟨_,rfl⟩
  obtain ⟨H37,Z,_⟩ := zeroStatusWrite H36 E37
  have last := done ha 114 rfl (by decide) s37 H37 M36 Z
  exact prepend ha H36 (loaded ha H36 M36) rfl (by decide) E37 rfl rfl rfl (items := []) rfl last

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have st : Steps a .amd (W e m a) :=
    ⟨beginRun ha he,
     buildMore ha he,
     buildDone ha he,
     decStart ha he,
     small ha he,
     unsorted ha he,
     removeMax ha he,
     leaf ha he,
     hasLeft ha he,
     onlyLeft ha he,
     both ha he,
     larger ha he,
     smaller ha he,
     inOrder ha he,
     needsSwap ha he,
     swapDown ha he,
     restart ha he,
     exitSort ha he⟩
  exact scheduleRun st e.cpu H0 (Kept.start he ha.2.memory) rfl
    (ha.2.argValues 0 (by simp [argsList])) (ha.2.argValues 1 (by simp [argsList]))

private def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    x = ⟨false,addr a.count,8⟩ ∨
    (∃ i, i < a.xs.length ∧ ∃ w, x = ⟨w,addr (cell a i),8⟩)

private theorem allowed (e : Env) (a : Args) (x : DataAccess)
    (hx : x ∈ accesses e a) : okAccess e a x := by
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨⟨i,t⟩,hr,hx⟩ := List.mem_flatMap.mp hx
    have h := (scheduleOk a .amd).2 _ hr
    apply Or.inr
    cases t <;> simp only [dataRow,List.mem_singleton,List.not_mem_nil] at hx
    · exact .inl hx
    · exact .inr ⟨_,h,false,hx⟩
    · exact .inr ⟨_,h,true,hx⟩
  · exact .inl (List.mem_singleton.mp hx)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e a x hraw with rfl | rfl | ⟨i,hi,w,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (within_of_add he.countFit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h := inside hi (within_of_add (cellFit he hi) (List.mem_range.mp hj))
    cases w
    · exact Or.inl h
    · exact h

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem lengthBound (e : Env) (m : Memory) (a : Args) (_he : Entry m a) :
    (trace e a).length ≤ stepBound m a := by
  rw [trace,List.length_map]
  exact (scheduleOk a .amd).1

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e a).length ≤ stepBound m a := lengthBound e m a he
  generalize trace e a = tr at hrun len
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  have live : tr.map Prod.snd ≠ [] := by
    cases tr
    · contradiction
    · simp
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := ⟨hs,mem.data⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => mem.frame _ hq
            rollback := fun failed _ _ => (failed hs).elim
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



private theorem samePath {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    trace e₁ a = trace e₂ a ∧ accesses e₁ a = accesses e₂ a := by
  obtain ⟨hb,_,_,_,_,hs,_⟩ := hp
  constructor
  · apply List.map_congr_left
    intro r _
    simp only [logRow,hb]
  · simp only [accesses,dataLog,hs]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath a hpub
  generalize trace e₁ a = t₁ at u ht
  generalize trace e₂ a = t₂ at v ht
  generalize accesses e₁ a = x₁ at u hd
  generalize accesses e₂ a = x₂ at v hd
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

abbrev ControlTrace : Prop := Lantern.Reference.SortU64.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath a hpub).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038,0x20080,[]⟩
  let mem : Mem := mkCodeMem base (imageBytes)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.entries)).set .rsi (addr args.count)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    change Entry mem.read args
    constructor
    case data => intro i hi;change i < 0 at hi;omega
    all_goals first | (unfold Fits; decide +kernel) | (unfold Apart; decide) | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
    exact mkCodeMem_bytesLoaded base imageBytes (by rw [bodySize];decide) (by rw [bodySize];decide)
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x20080 8 p)
        unfold Within
        omega
      · change ¬Within 0x20038 0 p; unfold Within; omega
    · intro p hp
      change Within 0x20038 0 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.SortU64
