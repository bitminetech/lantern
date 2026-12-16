import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.GetPtc
import LanternModels.X86_64.lantern_get_ptcImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_ptc

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetPtc Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_get_ptc.bytes0
  | .minimal => lantern_get_ptc.bytes1


abbrev stepBound (_m : Memory) (_a : Args) : Nat := 4120

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 48 }), 4⟩
private def i7 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdx, disp := 112 }), 4⟩
private def i11 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩
private def i14 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i18 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i22 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩
private def i25 : Instr := ⟨.jcc .b 53, 2⟩
private def i27 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def i31 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩
private def i34 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩
private def i38 : Instr := ⟨.jcc .ae 40, 2⟩
private def i40 (p : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i44 (p : Preset) : Instr := ⟨.bin .and .q (.reg .r8) (.imm (addr (slotsPerEpoch p - 1))), 4⟩
private def i48 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
private def i51 (p : Preset) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (GetPtc.shift p))), 4⟩
private def i55 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
private def i58 (p : Preset) : Instr := ⟨.bin .add .q (.reg .rax) (.imm (addr (start p))), 6⟩
private def i64 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩
private def i67 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rcx), 3⟩
private def i70 (p : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (addr (width p))), 5⟩
private abbrev i75 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private def i80 : Instr := ⟨.mov .d (.reg .rax) (.imm 71), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x06]),
   (3, i3, [0x4c, 0x8b, 0x4f, 0x30]),
   (7, i7, [0x4c, 0x8b, 0x52, 0x70]),
   (11, i11, [0x4c, 0x89, 0xc0]),
   (14, (i14 p), if p = .mainnet then [0x48, 0xc1, 0xe8, 0x05] else [0x48, 0xc1, 0xe8, 0x03]),
   (18, (i18 p), if p = .mainnet then [0x49, 0xc1, 0xe9, 0x05] else [0x49, 0xc1, 0xe9, 0x03]),
   (22, i22, [0x4c, 0x39, 0xd0]),
   (25, i25, [0x72, 0x35]),
   (27, i27, [0x48, 0x83, 0xc0, 0x01]),
   (31, i31, [0x4c, 0x29, 0xc8]),
   (34, i34, [0x48, 0x83, 0xf8, 0x03]),
   (38, i38, [0x73, 0x28]),
   (40, (i40 p), if p = .mainnet then [0x48, 0xc1, 0xe0, 0x05] else [0x48, 0xc1, 0xe0, 0x03]),
   (44, (i44 p), if p = .mainnet then [0x49, 0x83, 0xe0, 0x1f] else [0x49, 0x83, 0xe0, 0x07]),
   (48, i48, [0x4c, 0x01, 0xc0]),
   (51, (i51 p), if p = .mainnet then [0x48, 0xc1, 0xe0, 0x0c] else [0x48, 0xc1, 0xe0, 0x07]),
   (55, i55, [0x48, 0x01, 0xf8]),
   (58, (i58 p), if p = .mainnet then [0x48, 0x05, 0x40, 0xd7, 0x29, 0x00] else [0x48, 0x05, 0x48, 0x2d, 0x00, 0x00]),
   (64, i64, [0x48, 0x89, 0xc6]),
   (67, i67, [0x48, 0x89, 0xcf]),
   (70, (i70 p), if p = .mainnet then [0xb9, 0x00, 0x10, 0x00, 0x00] else [0xb9, 0x80, 0x00, 0x00, 0x00]),
   (75, i75, [0xf3, 0xa4]),
   (77, zeroStatus, [0x31, 0xc0]),
   (79, returnInstr, [0xc3]),
   (80, i80, [0xb8, 0x47, 0x00, 0x00, 0x00]),
   (85, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 86 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj => (regs g hg hc hd he8 h10 hs hj).trans (h.regs g hg hc hd he8 h10 hs hj),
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

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 86) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 86)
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
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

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

open lantern_db_size (put next)
def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4


private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdx + addr 112))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdx + addr 112)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s = (s.setReg .q .rax (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i11Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .r8) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i64Step {s : Cpu} (h : s.ms = none) :
    X86.step i64 s = (s.setReg .q .rsi (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i64Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i64Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s = (s.setReg .q .rdi (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (1) s.flags)).setReg .q .rax (s.regs.get .rax + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i31Step {s : Cpu} (h : s.ms = none) :
    X86.step i31 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax - s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i31Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i31 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax - s.regs.get .r9) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i31Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r8) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rdi) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i55Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .rdi) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i55Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i58Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i58 p) s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (addr (start p)) s.flags)).setReg .q .rax (s.regs.get .rax + addr (start p))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i58Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i58 p) s) :
    At e b (i+6) mem ∧ b.regs.get .rax = (s.regs.get .rax + addr (start p)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i58Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i44Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i44 p) s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8 &&& addr (slotsPerEpoch p - 1)) s.undefBit.1 s.flags)).setReg .q .r8 (s.regs.get .r8 &&& addr (slotsPerEpoch p - 1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i44Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i44 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 &&& addr (slotsPerEpoch p - 1)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i44Step p h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s =
      (s.setReg .d .rax (71#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (71#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i70Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i70 p) s =
      (s.setReg .d .rcx (addr (width p))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> cases p <;> rfl

private theorem i70Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i70 p) s) :
    At e b (i+5) mem ∧ b.regs.get .rcx = (addr (width p)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i70Step p h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hj rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i22Step {s : Cpu} (h : s.ms = none) :
    X86.step i22 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i22Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).flags := by
  rw [hb,i22Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i34Step {s : Cpu} (h : s.ms = none) :
    X86.step i34 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (3) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i34Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (3) s.flags)).flags := by
  rw [hb,i34Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump25 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 25 e.cpu.mem) (ht : t = step i25 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 80 else 27) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 27 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (53) = e.base + addr 80 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (53)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨80,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 80 else e.base+addr 27} := by
    rw [ht,i25,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump38 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 38 e.cpu.mem) (ht : t = step i38 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 80 else 40) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 40 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (40) = e.base + addr 80 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (40)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨80,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 80 else e.base+addr 40} := by
    rw [ht,i38,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
theorem scaleStep14 (p : Preset) (s : Cpu) (h : Live s) :
    step (i14 p) s = shifted s .shr .rax (log2SlotsPerEpoch p) (s.regs.get .rax >>> log2SlotsPerEpoch p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) ≠ 0 := by cases p <;> decide
  rw [i14, step_shift_reg_nonzero .shr .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i14Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i14 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep14 p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
theorem scaleStep18 (p : Preset) (s : Cpu) (h : Live s) :
    step (i18 p) s = shifted s .shr .r9 (log2SlotsPerEpoch p) (s.regs.get .r9 >>> log2SlotsPerEpoch p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) ≠ 0 := by cases p <;> decide
  rw [i18, step_shift_reg_nonzero .shr .q .r9 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i18Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i18 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep18 p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
theorem scaleStep40 (p : Preset) (s : Cpu) (h : Live s) :
    step (i40 p) s = shifted s .shl .rax (log2SlotsPerEpoch p) (s.regs.get .rax <<< log2SlotsPerEpoch p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) ≠ 0 := by cases p <;> decide
  rw [i40, step_shift_reg_nonzero .shl .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i40Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i40 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax <<< log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep40 p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
theorem scaleStep51 (p : Preset) (s : Cpu) (h : Live s) :
    step (i51 p) s = shifted s .shl .rax (GetPtc.shift p) (s.regs.get .rax <<< GetPtc.shift p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (GetPtc.shift p)) = GetPtc.shift p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (GetPtc.shift p)) ≠ 0 := by cases p <;> decide
  rw [i51, step_shift_reg_nonzero .shl .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i51Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i51 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax <<< GetPtc.shift p ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep51 p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem step_i75_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i75 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i75_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i75 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne

private theorem bytesLoaded_write_b {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a v : Val)
    (hnc : ¬((a - base).toNat < bytes.size)) :
    bytesLoaded bytes base (mem.writeSize .b a v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ a := by
    intro heq
    apply hnc
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    exact k.isLt
  rw [write_b_read_ne mem a _ v hne]
  exact (hload.2 k).2

private theorem addr_dst_ne_src_of_entry {dst src n j k : Nat}
    (hfitD : Fits dst n) (hfitS : Fits src n)
    (hord : Apart dst n src n ∨ dst ≤ src) (hj : j < k) (hk : k < n) :
    addr (src + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hs : src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
  have hd : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd] at ht
  rcases hord with (h1 | h2) | h3 <;> omega

private theorem addr_dst_ne_self_of_lt {dst n j k : Nat}
    (hfitD : Fits dst n) (hj : j < k) (hk : k < n) :
    addr (dst + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hklt : dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
  have hjlt : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hjlt] at ht
  omega

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def loopLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 75,i75),(e.base+addr 77,zeroStatus),(e.base+addr 79,returnInstr)]
  | n+1 => (e.base+addr 75,i75)::loopLog e n

def loopData (e : Env) (m : Memory) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨false,addr (source m a+k),1⟩ :: ⟨true,addr (a.out+k),1⟩ :: loopData e m a (k+1) n

private theorem iterate {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : available m a) (rem k : Nat) (hsum : rem + k = width a.preset)
    (s : Cpu) (h : At e s 75 s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrsi : s.regs.get .rsi = addr (source m a + k))
    (hrdi : s.regs.get .rdi = addr (a.out + k))
    (hload : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (hcopied : ∀ j < k, s.mem.read (addr (a.out + j)) = m (addr (source m a + j)))
    (hrest : ∀ p, (∀ j < k, p ≠ addr (a.out + j)) → s.mem.read p = m p) :
    Runs e m a s (loopLog e rem) (loopData e m a k rem) := by
  have hfitD := he.outFits
  have hb := srcBounds hit
  have hfitS : Fits (source m a) (width a.preset) := by
    have f := he.stateFits
    unfold Fits at f ⊢
    omega
  have hord : Apart a.out (width a.preset) (source m a) (width a.preset) ∨ a.out ≤ source m a := by
    have a1 := he.apartState
    unfold Apart at *
    omega
  have hn_lt : width a.preset < 2^64 := by cases a.preset <;> decide
  induction rem generalizing k s with
  | zero =>
    have hk : k = width a.preset := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i75 s = [] := by simp [accessOf, dataAccesses, hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i75 s := (step_i75_done s h.live hz).symm
    have H77 : At e t 77 s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl
    let b := step zeroStatus t
    obtain ⟨H79,z,_⟩ := i113Write (b := b) H77 rfl
    have ok : Post m a (b.regs.get .rax).toNat s.mem.read := by
      rw [z]
      apply postBytes hit (by rwa [← hk])
      intro p hp
      apply hrest
      intro j hj eq
      apply hp
      unfold Writable Within
      have lim : a.out+j < 2^64 := by unfold Fits at hfitD;omega
      rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]
      omega
    have finish := done he ha 79 rfl (by decide) b H79 hload ok
    have tail := prepend ha H77 hload (op := zeroStatus) rfl (by change 77+2 ≤ 86;decide)
      (show b = _ from rfl) rfl rfl rfl (items := []) rfl finish
    exact prepend ha h hload (op := i75) rfl (by change 75+2 ≤ 86;decide) ht rfl rfl rfl data tail
  | succ rem ih =>
    have hms := h.live
    have hdf := h.direction
    have hrip := h.pc
    have hk_lt : k < width a.preset := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hstep := step_i75_iter s hms hnz hdf
    let s1 := X86.step i75 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr 75 := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rsi : s1.regs.get .rsi = addr (source m a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdi .rsi (by decide),
        regs_set_same, hrsi]
      change BitVec.ofNat 64 (source m a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (source m a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rdi : s1.regs.get .rdi = addr (a.out + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (a.out + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.out + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hread_src : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (source m a + k))).zeroExtend 64 := by
      rw [hrsi]
      simp only [Mem.readSize, Size.bytes, Mem.readN]
      rw [hrest (addr (source m a + k)) (fun j hj => addr_dst_ne_src_of_entry hfitD hfitS hord hj hk_lt)]
      simp [BitVec.zeroExtend]
    have hs1_mem_eq : s1.mem = s.mem.writeSize .b (addr (a.out + k)) ((m (addr (source m a + k))).zeroExtend 64) := by
      dsimp [s1]; rw [hstep, hrdi, hread_src]
    have hs1_load : bytesLoaded (imageBytes a.preset) e.base s1.mem := by
      rw [hs1_mem_eq]
      apply bytesLoaded_write_b hload
      intro hlt
      have hw : spec.writable m a (addr (a.out + k)) := by
        have hklt : a.out + k < 2 ^ 64 := by unfold Fits at hfitD; omega
        change a.out ≤ (addr (a.out + k)).toNat ∧ (addr (a.out + k)).toNat < a.out + width a.preset
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]
        omega
      have hnc := ha.2.dataApart _ hw
      apply hnc
      unfold Contract.code
      rw [ha.1.size]
      exact hlt
    have hs1_copied : ∀ j < k + 1, s1.mem.read (addr (a.out + j)) = m (addr (source m a + j)) := by
      intro j hj
      rw [hs1_mem_eq]
      by_cases hjk : j = k
      · subst hjk; exact write_b_read_same s.mem _ _
      · have hj' : j < k := by omega
        rw [write_b_read_ne s.mem _ _ _ (addr_dst_ne_self_of_lt hfitD hj' hk_lt).symm]
        exact hcopied j hj'
    have hs1_rest : ∀ p, (∀ j < k + 1, p ≠ addr (a.out + j)) → s1.mem.read p = m p := by
      intro p hp
      rw [hs1_mem_eq, write_b_read_ne s.mem _ _ _ (hp k (by omega))]
      exact hrest p (fun j hj => hp j (by omega))
    have hs1 : At e s1 75 s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hsi.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc
      · dsimp [s1];rw [hstep];exact h.fp
    have tail := ih (k+1) (by omega) s1 hs1 hs1_rcx hs1_rsi hs1_rdi hs1_load hs1_copied hs1_rest
    have data : accessOf i75 s =
        ([⟨false, addr (source m a + k), 1⟩, ⟨true, addr (a.out + k), 1⟩] : List DataAccess) := by
      simp [accessOf, dataAccesses, hrsi, hrdi, Size.bytes, show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i75) rfl (by change 75+2 ≤ 86;decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail

def missLog (e : Env) : Log := [(e.base+addr 80,i80),(e.base+addr 85,returnInstr)]

def copyLog (e : Env) (a : Args) : Log :=
  (e.base+addr 40,(i40 a.preset)) :: (e.base+addr 44,(i44 a.preset)) :: (e.base+addr 48,i48) :: (e.base+addr 51,(i51 a.preset)) :: (e.base+addr 55,i55) :: (e.base+addr 58,(i58 a.preset)) :: (e.base+addr 64,i64) :: (e.base+addr 67,i67) :: (e.base+addr 70,(i70 a.preset)) :: loopLog e (width a.preset)

def deltaLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 27,i27) :: (e.base+addr 31,i31) :: (e.base+addr 34,i34) :: (e.base+addr 38,i38) :: if 3 ≤ (delta m a).toNat then missLog e else copyLog e a

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 7,i7) :: (e.base+addr 11,i11) :: (e.base+addr 14,(i14 a.preset)) :: (e.base+addr 18,(i18 a.preset)) :: (e.base+addr 22,i22) :: (e.base+addr 25,i25) :: if epoch m a < forkEpoch m a then missLog e else deltaLog e m a

def deltaData (e : Env) (m : Memory) (a : Args) :=
  if 3 ≤ (delta m a).toNat then returnData e else loopData e m a 0 (width a.preset)

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.slot,8⟩ :: ⟨false,addr (a.state+48),8⟩ :: ⟨false,addr (a.config+112),8⟩ ::
    if epoch m a < forkEpoch m a then returnData e else deltaData e m a

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s80 : Cpu) (H80 : At e s80 80 e.cpu.mem) (miss : ¬available m a) :
    Runs e m a s80 (missLog e) (returnData e) := by
  obtain ⟨s85,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H85,set80,keep80⟩ := i80Write H80 eq80
  have ok : Post m a (s85.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set80,show e.cpu.mem.read = m from funext ha.2.memory]; exact postError miss
  have rest := done he ha 85 rfl (by decide) s85 H85 (H85.memory ▸ loaded ha H85) ok
  have run80 := prepend ha H80 (loaded ha H80) (op := i80) rfl (by change 80 + 5 ≤ 86;decide) eq80 rfl rfl rfl (items := []) rfl rest
  exact run80

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : available m a) (s40 : Cpu) (H40 : At e s40 40 e.cpu.mem)
    (state : s40.regs.get .rdi = addr a.state) (out : s40.regs.get .rcx = addr a.out)
    (req : s40.regs.get .r8 = addr (requested m a)) (diff : s40.regs.get .rax = delta m a) :
    Runs e m a s40 (copyLog e a) (loopData e m a 0 (width a.preset)) := by
  obtain ⟨s44,eq40⟩ : ∃ t, t = step (i40 a.preset) s40 := ⟨_,rfl⟩
  obtain ⟨H44,set40,keep40⟩ := i40Write a.preset H40 eq40
  obtain ⟨s48,eq44⟩ : ∃ t, t = step (i44 a.preset) s44 := ⟨_,rfl⟩
  obtain ⟨H48,set44,keep44⟩ := i44Write a.preset H44 eq44
  obtain ⟨s51,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  obtain ⟨H51,set48,keep48⟩ := i48Write H48 eq48
  obtain ⟨s55,eq51⟩ : ∃ t, t = step (i51 a.preset) s51 := ⟨_,rfl⟩
  obtain ⟨H55,set51,keep51⟩ := i51Write a.preset H51 eq51
  obtain ⟨s58,eq55⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  obtain ⟨H58,set55,keep55⟩ := i55Write H55 eq55
  obtain ⟨s64,eq58⟩ : ∃ t, t = step (i58 a.preset) s58 := ⟨_,rfl⟩
  obtain ⟨H64,set58,keep58⟩ := i58Write a.preset H58 eq58
  obtain ⟨s67,eq64⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H67,set64,keep64⟩ := i64Write H64 eq64
  obtain ⟨s70,eq67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H70,set67,keep67⟩ := i67Write H67 eq67
  obtain ⟨s75,eq70⟩ : ∃ t, t = step (i70 a.preset) s70 := ⟨_,rfl⟩
  obtain ⟨H75,set70,keep70⟩ := i70Write a.preset H70 eq70
  have ix : s51.regs.get .rax = addr (index m a) := by
    rw [set48,keep44 .rax (by decide),set40,diff,set44,keep40 .r8 (by decide),req,offsetEq hit]
  have st : s55.regs.get .rdi = addr a.state := by rw [keep51 .rdi (by decide), keep48 .rdi (by decide), keep44 .rdi (by decide), keep40 .rdi (by decide), state]
  have hh : s64.regs.get .rax = addr (source m a) := by
    rw [set58,set55,set51,ix,scaleEq,st,BitVec.add_comm _ (addr a.state),
      BitVec.add_assoc,BitVec.add_comm _ (addr (start a.preset)),← BitVec.add_assoc,
      ← BitVec.ofNat_add,← BitVec.ofNat_add]
    rfl
  have src75 : s75.regs.get .rsi = addr (source m a) := by
    rw [keep70 .rsi (by decide),keep67 .rsi (by decide),set64,hh]
  have dst75 : s75.regs.get .rdi = addr a.out := by
    rw [keep70 .rdi (by decide),set67]
    exact by rw [keep64 .rcx (by decide), keep58 .rcx (by decide), keep55 .rcx (by decide), keep51 .rcx (by decide), keep48 .rcx (by decide), keep44 .rcx (by decide), keep40 .rcx (by decide), out]
  have h75 : At e s75 75 s75.mem := by rw [H75.memory];exact H75
  have tail := iterate he ha hit (width a.preset) 0 rfl s75 h75 set70 src75 dst75 (loaded ha H75)
    (by simp) (by rw [H75.memory];exact fun p _ => ha.2.memory p)
  have rest := tail
  have run70 := prepend ha H70 (loaded ha H70) (op := (i70 a.preset)) rfl (by change 70 + 5 ≤ 86;decide) eq70 rfl rfl rfl (items := []) rfl rest
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by change 67 + 3 ≤ 86;decide) eq67 rfl rfl rfl (items := []) rfl run70
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by change 64 + 3 ≤ 86;decide) eq64 rfl rfl rfl (items := []) rfl run67
  have run58 := prepend ha H58 (loaded ha H58) (op := (i58 a.preset)) rfl (by change 58 + 6 ≤ 86;decide) eq58 rfl rfl rfl (items := []) rfl run64
  have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 3 ≤ 86;decide) eq55 rfl rfl rfl (items := []) rfl run58
  have run51 := prepend ha H51 (loaded ha H51) (op := (i51 a.preset)) rfl (by change 51 + 4 ≤ 86;decide) eq51 rfl rfl rfl (items := []) rfl run55
  have run48 := prepend ha H48 (loaded ha H48) (op := i48) rfl (by change 48 + 3 ≤ 86;decide) eq48 rfl rfl rfl (items := []) rfl run51
  have run44 := prepend ha H44 (loaded ha H44) (op := (i44 a.preset)) rfl (by change 44 + 4 ≤ 86;decide) eq44 rfl rfl rfl (items := []) rfl run48
  have run40 := prepend ha H40 (loaded ha H40) (op := (i40 a.preset)) rfl (by change 40 + 4 ≤ 86;decide) eq40 rfl rfl rfl (items := []) rfl run44
  exact run40

private theorem ccAbove (x y : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_lt]

private theorem adjust {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (fork : ¬epoch m a < forkEpoch m a) (s27 : Cpu) (H27 : At e s27 27 e.cpu.mem)
    (state : s27.regs.get .rdi = addr a.state) (out : s27.regs.get .rcx = addr a.out)
    (req : s27.regs.get .r8 = addr (requested m a)) (cur : s27.regs.get .r9 = addr (nowEpoch m a))
    (ep : s27.regs.get .rax = addr (epoch m a)) :
    Runs e m a s27 (deltaLog e m a) (deltaData e m a) := by
  unfold deltaLog deltaData
  obtain ⟨s31,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  obtain ⟨H31,set27,keep27⟩ := i27Write H27 eq27
  obtain ⟨s34,eq31⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  obtain ⟨H34,set31,keep31⟩ := i31Write H31 eq31
  obtain ⟨s38,eq34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  obtain ⟨H38,regs34,flags34⟩ := i34Write H34 eq34
  obtain ⟨s40,eq38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  have diff : s34.regs.get .rax = delta m a := by
    rw [set31,set27,ep,keep27 .r9 (by decide),cur];rfl
  obtain ⟨H40,regs38⟩ := jump38 ha H38 eq38 (3 ≤ (delta m a).toNat) (by
    change Cc.eval .ae _ = _
    rw [flags34]
    change Cc.eval .ae (Flags.sub .q _ _ _) = _
    rw [ccAbove,diff];rfl)
  by_cases b : 3 ≤ (delta m a).toNat
  · rw [ite_eq_left b] at H40
    simp only [ite_eq_left b]
    have fail : ¬available m a := fun h => Nat.not_lt_of_ge b ((deltaOk m a).mpr h.2)
    have rest := miss he ha s40 H40 fail
    have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 2 ≤ 86;decide) eq38 rfl rfl rfl (items := []) rfl rest
    have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 4 ≤ 86;decide) eq34 rfl rfl rfl (items := []) rfl run38
    have run31 := prepend ha H31 (loaded ha H31) (op := i31) rfl (by change 31 + 3 ≤ 86;decide) eq31 rfl rfl rfl (items := []) rfl run34
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 4 ≤ 86;decide) eq27 rfl rfl rfl (items := []) rfl run31
    exact run27
  rw [ite_eq_right b] at H40
  simp only [ite_eq_right b]
  have hit : available m a := ⟨by omega,(deltaOk m a).mp (by omega)⟩
  have state40 : s40.regs.get .rdi = addr a.state := by rw [regs38, regs34, keep31 .rdi (by decide), keep27 .rdi (by decide), state]
  have out40 : s40.regs.get .rcx = addr a.out := by rw [regs38, regs34, keep31 .rcx (by decide), keep27 .rcx (by decide), out]
  have req40 : s40.regs.get .r8 = addr (requested m a) := by rw [regs38, regs34, keep31 .r8 (by decide), keep27 .r8 (by decide), req]
  have rest := copy he ha hit s40 H40 state40 out40 req40 (by rw [regs38,regs34,diff])
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 2 ≤ 86;decide) eq38 rfl rfl rfl (items := []) rfl rest
  have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 4 ≤ 86;decide) eq34 rfl rfl rfl (items := []) rfl run38
  have run31 := prepend ha H31 (loaded ha H31) (op := i31) rfl (by change 31 + 3 ≤ 86;decide) eq31 rfl rfl rfl (items := []) rfl run34
  have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 4 ≤ 86;decide) eq27 rfl rfl rfl (items := []) rfl run31
  exact run27
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have slot : s0.regs.get .rsi = addr a.slot := ha.2.argValues 1 (by simp [argsList])
  have cfg : s0.regs.get .rdx = addr a.config := ha.2.argValues 2 (by simp [argsList])
  have out : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  unfold trace accesses
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have ptr0 : s0.regs.get .rsi = addr a.slot := by rw [slot]
  have loc0 : s0.regs.get .rsi + addr 0 = addr (a.slot) := by
    rw [ptr0,← BitVec.ofNat_add] <;> rfl
  have load0 : s0.mem.readSize .q (s0.regs.get .rsi + addr 0) = addr (u64At m (a.slot)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.slotFits
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.slot),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  obtain ⟨s7,eq3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H7,set3,keep3⟩ := i3Write H3 eq3
  have ptr3 : s3.regs.get .rdi = addr a.state := by rw [keep0 .rdi (by decide), state]
  have loc3 : s3.regs.get .rdi + addr 48 = addr (a.state+48) := by
    rw [ptr3,← BitVec.ofNat_add] <;> rfl
  have load3 : s3.mem.readSize .q (s3.regs.get .rdi + addr 48) = addr (u64At m (a.state+48)) := by
    rw [loc3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.stateFits;have := stateSize a.preset;unfold Fits at *;omega)
  have obs3 : accessOf i3 s3 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset] <;> simpa [addr] using loc3
  obtain ⟨s11,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H11,set7,keep7⟩ := i7Write H7 eq7
  have ptr7 : s7.regs.get .rdx = addr a.config := by rw [keep3 .rdx (by decide), keep0 .rdx (by decide), cfg]
  have loc7 : s7.regs.get .rdx + addr 112 = addr (a.config+112) := by
    rw [ptr7,← BitVec.ofNat_add] <;> rfl
  have load7 : s7.mem.readSize .q (s7.regs.get .rdx + addr 112) = addr (u64At m (a.config+112)) := by
    rw [loc7,H7.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.configFits;unfold Fits at *;omega)
  have obs7 : accessOf i7 s7 = [⟨false,addr (a.config+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset] <;> simpa [addr] using loc7
  obtain ⟨s14,eq11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,set11,keep11⟩ := i11Write H11 eq11
  obtain ⟨s18,eq14⟩ : ∃ t, t = step (i14 a.preset) s14 := ⟨_,rfl⟩
  obtain ⟨H18,set14,keep14⟩ := i14Write a.preset H14 eq14
  obtain ⟨s22,eq18⟩ : ∃ t, t = step (i18 a.preset) s18 := ⟨_,rfl⟩
  obtain ⟨H22,set18,keep18⟩ := i18Write a.preset H18 eq18
  obtain ⟨s25,eq22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  obtain ⟨H25,regs22,flags22⟩ := i22Write H22 eq22
  obtain ⟨s27,eq25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  have req : s11.regs.get .r8 = addr (requested m a) := by
    rw [keep7 .r8 (by decide),keep3 .r8 (by decide),set0,load0];rfl
  have ep : s22.regs.get .rax = addr (epoch m a) := by
    rw [keep18 .rax (by decide),set14,set11,req,quotient a.preset (show requested m a < 2^64 from GetPtc.u64At_lt ..)]
    rfl
  have cur : s22.regs.get .r9 = addr (nowEpoch m a) := by
    rw [set18,keep14 .r9 (by decide),keep11 .r9 (by decide),keep7 .r9 (by decide),set3,load3,
      quotient a.preset (GetPtc.u64At_lt ..)]
    rfl
  have fork : s22.regs.get .r10 = addr (forkEpoch m a) := by
    rw [keep18 .r10 (by decide),keep14 .r10 (by decide),keep11 .r10 (by decide),set7,load7];rfl
  obtain ⟨H27,regs25⟩ := jump25 ha H25 eq25 (epoch m a < forkEpoch m a) (by
    rw [flags22]
    change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [ccBelow,ep,fork]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (epochBound m a),
      Nat.mod_eq_of_lt (show forkEpoch m a < 2^64 from GetPtc.u64At_lt ..)])
  by_cases b : epoch m a < forkEpoch m a
  · rw [ite_eq_left b] at H27
    simp only [ite_eq_left b]
    have rest := miss he ha s27 H27 (fun h => Nat.not_le_of_gt b h.1)
    have run25 := prepend ha H25 (loaded ha H25) (op := i25) rfl (by change 25 + 2 ≤ 86;decide) eq25 rfl rfl rfl (items := []) rfl rest
    have run22 := prepend ha H22 (loaded ha H22) (op := i22) rfl (by change 22 + 3 ≤ 86;decide) eq22 rfl rfl rfl (items := []) rfl run25
    have run18 := prepend ha H18 (loaded ha H18) (op := (i18 a.preset)) rfl (by change 18 + 4 ≤ 86;decide) eq18 rfl rfl rfl (items := []) rfl run22
    have run14 := prepend ha H14 (loaded ha H14) (op := (i14 a.preset)) rfl (by change 14 + 4 ≤ 86;decide) eq14 rfl rfl rfl (items := []) rfl run18
    have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 3 ≤ 86;decide) eq11 rfl rfl rfl (items := []) rfl run14
    have run7 := prepend ha H7 (loaded ha H7) (op := i7) rfl (by change 7 + 4 ≤ 86;decide) eq7 rfl rfl rfl obs7 run11
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 4 ≤ 86;decide) eq3 rfl rfl rfl obs3 run7
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 86;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  rw [ite_eq_right b] at H27
  simp only [ite_eq_right b]
  have state27 : s27.regs.get .rdi = addr a.state := by rw [regs25, regs22, keep18 .rdi (by decide), keep14 .rdi (by decide), keep11 .rdi (by decide), keep7 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have out27 : s27.regs.get .rcx = addr a.out := by rw [regs25, regs22, keep18 .rcx (by decide), keep14 .rcx (by decide), keep11 .rcx (by decide), keep7 .rcx (by decide), keep3 .rcx (by decide), keep0 .rcx (by decide), out]
  have req27 : s27.regs.get .r8 = addr (requested m a) := by rw [regs25, regs22, keep18 .r8 (by decide), keep14 .r8 (by decide), keep11 .r8 (by decide), req]
  have cur27 : s27.regs.get .r9 = addr (nowEpoch m a) := by rw [regs25, regs22, cur]
  have ep27 : s27.regs.get .rax = addr (epoch m a) := by rw [regs25, regs22, ep]
  have rest := adjust he ha b s27 H27 state27 out27 req27 cur27 ep27
  have run25 := prepend ha H25 (loaded ha H25) (op := i25) rfl (by change 25 + 2 ≤ 86;decide) eq25 rfl rfl rfl (items := []) rfl rest
  have run22 := prepend ha H22 (loaded ha H22) (op := i22) rfl (by change 22 + 3 ≤ 86;decide) eq22 rfl rfl rfl (items := []) rfl run25
  have run18 := prepend ha H18 (loaded ha H18) (op := (i18 a.preset)) rfl (by change 18 + 4 ≤ 86;decide) eq18 rfl rfl rfl (items := []) rfl run22
  have run14 := prepend ha H14 (loaded ha H14) (op := (i14 a.preset)) rfl (by change 14 + 4 ≤ 86;decide) eq14 rfl rfl rfl (items := []) rfl run18
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 3 ≤ 86;decide) eq11 rfl rfl rfl (items := []) rfl run14
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) rfl (by change 7 + 4 ≤ 86;decide) eq7 rfl rfl rfl obs7 run11
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 4 ≤ 86;decide) eq3 rfl rfl rfl obs3 run7
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 86;decide) eq0 rfl rfl rfl obs0 run3
  exact run0

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    (∃ q, Writable a q ∧ x = ⟨true,q,1⟩) ∨ (∃ q, Readable a q ∧ x = ⟨false,q,1⟩) ∨
    (∃ p, Inside a p ∧ x = ⟨false,addr p,8⟩)

private def Good (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) := by
  have ret : Good e a (returnData e) := fun _ h => Or.inl (List.mem_singleton.mp h)
  have loop (hit : available m a) (k n : Nat) (lim : k+n = width a.preset) :
      Good e a (loopData e m a k n) := by
    induction n generalizing k with
    | zero => exact ret
    | succ n ih =>
      intro x hx
      rw [loopData] at hx
      have b := srcBounds hit
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;left
        refine ⟨_,Or.inl ?_,rfl⟩
        have hf := he.stateFits
        unfold Fits at hf
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inr (Or.inl ⟨addr (a.out+k),by simpa only [Writable,← BitVec.ofNat_add] using within_of_add he.outFits (by omega : k < width a.preset),rfl⟩)
      exact ih (k+1) (by omega) x hx
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact Or.inr (Or.inr (Or.inr ⟨_,Or.inr (Or.inl rfl),rfl⟩))
  · have := stateSize a.preset
    exact Or.inr (Or.inr (Or.inr ⟨a.state+48,Or.inl (by omega),rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_,Or.inr (Or.inr rfl),rfl⟩))
  split at hx
  · exact ret _ hx
  · next fork =>
    unfold deltaData at hx
    split at hx
    · exact ret _ hx
    · exact loop ⟨by omega,(deltaOk m a).mp (by omega)⟩ 0 _ (Nat.zero_add _) _ hx
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < 1 := List.mem_range.mp hj
    have : j = 0 := by omega
    subst j
    simp [addr]
    exact fit
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < 1 := List.mem_range.mp hj
    have : j = 0 := by omega
    subst j
    simp [addr]
    exact fit
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fit.read he (List.mem_range.mp hj)
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  have len (n : Nat) : (loopLog e n).length = n+3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [loopLog,List.length_cons,ih]
  constructor
  · have lim : width a.preset ≤ 4096 := by cases a.preset <;> decide
    by_cases b : epoch m a < forkEpoch m a <;> by_cases c : 3 ≤ (delta m a).toNat <;>
      simp only [trace,b,c,ite_true,ite_false,deltaLog,missLog,copyLog,len,List.length_cons,
        List.length_nil,stepBound] <;> omega
  · simp only [trace,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]
attribute [local irreducible] result

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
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
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  obtain ⟨c,r,f⟩ := same he hm
  have d : source m₁ a = source m₂ a := by simp only [source,row,index,nowEpoch,c,r]
  have data (k n : Nat) : loopData e₁ m₁ a k n = loopData e₂ m₂ a k n := by
    induction n generalizing k with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ n ih => simp only [loopData,ih,d]
  have loop (n : Nat) : loopLog e₁ n = loopLog e₂ n := by
    induction n with
    | zero => simp only [loopLog,hp.1]
    | succ n ih => simp only [loopLog,ih,hp.1]
  simp only [trace,accesses,deltaData,deltaLog,copyLog,missLog,loop,data,delta,epoch,nowEpoch,c,r,f,
    returnData,hp.1,hp.2.2.2.2.2.1] <;> exact ⟨rfl,rfl⟩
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

abbrev ControlTrace : Prop := Lantern.Reference.GetPtc.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal,0x20038,0x24000,0x28000,0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.slot)).set .rdx
      (addr args.config)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0x3948 p ∨ Within 0x24000 8 p ∨ Within 0x28000 120 p)
        unfold Within
        omega
      · change ¬Within 0x30000 128 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 128 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_get_ptc

namespace Lantern.X86_64.lantern_get_ptc

abbrev machine := Lantern.Proofs.X86_64.lantern_get_ptc.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_ptc.stepBound

theorem equal : Lantern.Reference.GetPtc.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_ptc.equal

theorem publicTrace : Lantern.Reference.GetPtc.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_ptc.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetPtc.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_ptc.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_get_ptc.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_get_ptc.controlTrace

end Lantern.X86_64.lantern_get_ptc
