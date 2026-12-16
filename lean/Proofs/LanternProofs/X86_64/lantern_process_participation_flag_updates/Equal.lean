import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ParticipationFlagUpdates
import LanternModels.X86_64.lantern_process_participation_flag_updatesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_process_participation_flag_updates

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ParticipationFlagUpdates Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_process_participation_flag_updates.bytes0
  | .minimal => lantern_process_participation_flag_updates.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 28+flags _m a+size _m a

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .r10) (.reg .rcx), 3⟩
private def i3 (p : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := addr (head p) }), 7⟩
private def i10 (p : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := addr (head p+16) }), 7⟩
private def i17 (p : Preset) : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := addr (head p+24) }), 7⟩
private def i24 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r9), 3⟩
private def i27 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
private def i30 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
private def i33 : Instr := ⟨.jcc .b 61, 2⟩
private def i35 (p : Preset) : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := addr (validators p) }), 7⟩
private def i42 (p : Preset) : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := addr (head p+160) }), 7⟩
private def i49 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r9), 3⟩
private def i52 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
private def i55 : Instr := ⟨.jcc .b 39, 2⟩
private def i57 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := addr (head p+8) }) (.reg .rcx), 7⟩
private def i64 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := addr (head p+24) }) (.reg .rax), 7⟩
private def i71 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i74 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩
private def i77 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩
private abbrev i80 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private def i82 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r9), 3⟩
private def i85 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev i90 : Instr := ⟨.repstrop .rep .stos .b, 2⟩
private def i92 : Instr := ⟨.mov .q (.mem { base := some .r10 }) (.reg .rax), 3⟩
private def i96 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x49, 0x89, 0xca]),
   (3, (i3 p), if p = .mainnet then [0x4c, 0x8b, 0x87, 0x48, 0x01, 0x29, 0x00] else [0x4c, 0x8b, 0x87, 0x48, 0x1b, 0x00, 0x00]),
   (10, (i10 p), if p = .mainnet then [0x4c, 0x8b, 0x8f, 0x58, 0x01, 0x29, 0x00] else [0x4c, 0x8b, 0x8f, 0x58, 0x1b, 0x00, 0x00]),
   (17, (i17 p), if p = .mainnet then [0x48, 0x8b, 0x8f, 0x60, 0x01, 0x29, 0x00] else [0x48, 0x8b, 0x8f, 0x60, 0x1b, 0x00, 0x00]),
   (24, i24, [0x4c, 0x89, 0xca]),
   (27, i27, [0x4c, 0x29, 0xc2]),
   (30, i30, [0x48, 0x39, 0xca]),
   (33, i33, [0x72, 0x3d]),
   (35, (i35 p), if p = .mainnet then [0x48, 0x8b, 0x87, 0x30, 0x01, 0x08, 0x00] else [0x48, 0x8b, 0x87, 0x30, 0x11, 0x00, 0x00]),
   (42, (i42 p), if p = .mainnet then [0x48, 0x8b, 0x97, 0xe8, 0x01, 0x29, 0x00] else [0x48, 0x8b, 0x97, 0xe8, 0x1b, 0x00, 0x00]),
   (49, i49, [0x4c, 0x29, 0xca]),
   (52, i52, [0x48, 0x39, 0xc2]),
   (55, i55, [0x72, 0x27]),
   (57, (i57 p), if p = .mainnet then [0x48, 0x89, 0x8f, 0x50, 0x01, 0x29, 0x00] else [0x48, 0x89, 0x8f, 0x50, 0x1b, 0x00, 0x00]),
   (64, (i64 p), if p = .mainnet then [0x48, 0x89, 0x87, 0x60, 0x01, 0x29, 0x00] else [0x48, 0x89, 0x87, 0x60, 0x1b, 0x00, 0x00]),
   (71, i71, [0x49, 0x01, 0xf9]),
   (74, i74, [0x4c, 0x01, 0xc7]),
   (77, i77, [0x4c, 0x89, 0xce]),
   (80, i80, [0xf3, 0xa4]),
   (82, i82, [0x4c, 0x89, 0xcf]),
   (85, i85, [0x48, 0x89, 0xc1]),
   (88, zeroStatus, [0x31, 0xc0]),
   (90, i90, [0xf3, 0xaa]),
   (92, i92, [0x49, 0x89, 0x02]),
   (95, returnInstr, [0xc3]),
   (96, i96, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (101, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 102 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk => (regs g hg hc hd he8 h10 hs hj hk).trans (h.regs g hg hc hd he8 h10 hs hj hk),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
    (fits : i + op.len ≤ 102) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 102)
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


private theorem i3Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i3 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (head p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i3Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i3 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (head p))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i10Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i10 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i10Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i17 p) s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+24)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i17Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i17 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+24))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i35Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i35 p) s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (validators p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i35Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i35 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr (validators p))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i35Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i42Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i42 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+160)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i42Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i42 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+160))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .r10 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i24Step {s : Cpu} (h : s.ms = none) :
    X86.step i24 s = (s.setReg .q .rdx (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i24Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i24 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .r9) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i24Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s = (s.setReg .q .rsi (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i77Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .r9) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i77Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s = (s.setReg .q .rdi (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .r9) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step i85 s = (s.setReg .q .rcx (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i85Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r8) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .r8) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i49Step {s : Cpu} (h : s.ms = none) :
    X86.step i49 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r9) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i49Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .r9) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i49Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i71Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i74Step {s : Cpu} (h : s.ms = none) :
    X86.step i74 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .r8) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .r8) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i74Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i30Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i52Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i52Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump33 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 33 e.cpu.mem) (ht : t = step i33 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 96 else 35) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 35 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (61) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (61)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 35} := by
    rw [ht,i33,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump55 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 55 e.cpu.mem) (ht : t = step i55 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 96 else 57) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 57 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (39) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (39)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 57} := by
    rw [ht,i55,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem step_i80_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i80 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i80_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i80 s = { s with rip := s.rip + 2#64 } := by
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
private theorem step_i90_nonzero (s : Cpu) (hlive : s.ms = none)
    (hcx : s.regs.get .rcx ≠ 0#64) (hdf : s.flags.df = false) (hrax : s.regs.get .rax = 0#64) :
    X86.step i90 s =
      { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := ((s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64)) } := by
  have hrep : repApplies .rep .stos = true := rfl
  simp [X86.step, Cpu.stopped, hlive, hrep, hcx, stringIter, hdf, Size.bytes,
    Cpu.getReg, hrax, Cpu.writeMem, Mem.writeSize, Mem.writeN,
    Value.trunc, Size.mask, Cpu.setReg, Cpu.setRip, RepPrefix.terminates]
private theorem step_i90_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i90 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem i57Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i57 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+8)) (s.regs.get .rcx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i64Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i64 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+24)) (s.regs.get .rax)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i92Step {s : Cpu} (h : s.ms = none) :
    X86.step i92 s = (s.writeMem .q (s.regs.get .r10) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def clearLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 90,i90),(e.base+addr 92,i92),(e.base+addr 95,returnInstr)]
  | n+1 => (e.base+addr 90,i90)::clearLog e n

def clearData (e : Env) (m : Memory) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => ⟨true,addr a.out,8⟩ :: returnData e
  | n+1 => ⟨true,addr (curr m a+k),1⟩ :: clearData e m a (k+1) n

def loopLog (e : Env) (m : Memory) (a : Args) : Nat → Log
  | 0 => (e.base+addr 80,i80)::(e.base+addr 82,i82)::(e.base+addr 85,i85)::
      (e.base+addr 88,zeroStatus)::clearLog e (size m a)
  | n+1 => (e.base+addr 80,i80)::loopLog e m a n

def loopData (e : Env) (m : Memory) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => clearData e m a 0 (size m a)
  | n+1 => ⟨false,addr (curr m a+k),1⟩ :: ⟨true,addr (prev m a+k),1⟩ :: loopData e m a (k+1) n

private theorem preserveImage {e : Env} {m : Memory} {a : Args} {x : Nat} (ha : admitted e m a)
    (he : Entry m a) {b : Mem} (hload : bytesLoaded (imageBytes a.preset) e.base b)
    (h : Inside a x 1) (v : Val) :
    bytesLoaded (imageBytes a.preset) e.base (b.writeSize .b (addr x) v) := by
  apply bytesLoaded_write_b hload
  intro hlt
  have hw : spec.writable m a (addr x) := by
    apply h.wr
    have := h.fits he
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  apply ha.2.dataApart _ hw
  unfold Contract.code
  rw [ha.1.size]
  exact hlt

private theorem clearLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient m a) (rem k : Nat) (hsum : rem+k = size m a)
    (s : Cpu) (h : At e s 90 s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrdi : s.regs.get .rdi = addr (curr m a+k))
    (zero : s.regs.get .rax = 0) (out : s.regs.get .r10 = addr a.out)
    (hload : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (pref : Prefix m a (flags m a) k s.mem.read) :
    Runs e m a s (clearLog e rem) (clearData e m a k rem) := by
  have lim := bounds he hit
  have hn_lt := (small lim).2
  induction rem generalizing k s with
  | zero =>
    have hk : k = size m a := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i90 s = [] := by simp [accessOf,dataAccesses,hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i90 s := (step_i90_done s h.live hz).symm
    have H : At e t 92 s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
    let b := step i92 t
    have v : t.regs.get .rax = 0 := zero
    have loc : t.regs.get .r10 = addr a.out := out
    have B : At e b 95 (s.mem.writeSize .q (addr a.out) 0) := by
      dsimp [b];rw [i92Step H.live,loc,v]
      exact ⟨H.live,by rw [Cpu.setRip_rip,H.pc,BitVec.add_assoc];rfl,rfl,H.regs,H.direction,H.fp⟩
    obtain ⟨img,w⟩ := write ha hload a.out 0 he.outFits (by decide) (fun _ h => .inl h)
    have z : b.regs.get .rax = 0 := by dsimp [b];rw [i92Step H.live];exact v
    have last := done he ha 95 rfl (by decide) b B img (by
      rw [z];exact pref.finish he hit (by unfold blocks8;omega) (by unfold blocks8;omega) w)
    have obs : accessOf i92 t = [⟨true,addr a.out,8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i92,Ea.addr,Ea.offset,loc]
    have tail := prepend ha H hload (op := i92) rfl (by decide)
      (show b = _ from rfl) rfl rfl rfl obs last
    exact prepend ha h hload (op := i90) rfl (by decide) ht rfl rfl rfl data tail
  | succ rem ih =>
    have hms := h.live
    have hdf := h.direction
    have hrip := h.pc
    have hk_lt : k < size m a := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hstep := step_i90_nonzero s hms hnz hdf zero
    let s1 := X86.step i90 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr 90 := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rdi : s1.regs.get .rdi = addr (curr m a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (curr m a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (curr m a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have inside : Inside a (curr m a+k) 1 := currInside lim (.inr (by unfold blocks8;omega))
    have wm : s1.mem = s.mem.writeSize .b (addr (curr m a+k)) 0 := by
      dsimp [s1];rw [hstep,hrdi];rfl
    have hs1 : At e s1 90 s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc hx
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc hx
      · dsimp [s1];rw [hstep];exact h.fp
    have keep : ∀ g, g ≠ .rcx → g ≠ .rdi → s1.regs.get g = s.regs.get g := by
      intro g hc hd
      dsimp [s1];rw [hstep,regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm]
    have next : Prefix m a (flags m a) (k+1) s1.mem.read := by
      apply pref.clear lim (by unfold blocks8;omega) (by unfold blocks8;omega)
      · intro x hx
        have : x = 0 := by omega
        subst x;rw [wm];exact write_b_read_same _ _ 0
      · intro q hq
        rw [wm]
        apply write_b_read_ne
        intro eq
        have := inside.fits he
        unfold Fits at this
        apply hq
        unfold Within
        rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
    have tail := ih (k+1) (by omega) s1 hs1 hs1_rcx hs1_rdi
      (by rw [keep _ (by decide) (by decide),zero]) (by rw [keep _ (by decide) (by decide),out])
      (by rw [wm];exact preserveImage ha he hload inside 0) next
    have data : accessOf i90 s = [⟨true,addr (curr m a+k),1⟩] := by
      simp [accessOf,dataAccesses,hrdi,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i90) rfl (by decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail

private theorem copyLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient m a) (rem k : Nat) (hsum : rem+k = flags m a)
    (s : Cpu) (h : At e s 80 s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrdi : s.regs.get .rdi = addr (prev m a+k))
    (hrsi : s.regs.get .rsi = addr (curr m a+k)) (cu : s.regs.get .r9 = addr (curr m a))
    (nv : s.regs.get .rax = addr (size m a)) (out : s.regs.get .r10 = addr a.out)
    (hload : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (pref : Prefix m a k 0 s.mem.read) :
    Runs e m a s (loopLog e m a rem) (loopData e m a k rem) := by
  have lim := bounds he hit
  have hn_lt := (small lim).1
  induction rem generalizing k s with
  | zero =>
    have hk : k = flags m a := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i80 s = [] := by simp [accessOf,dataAccesses,hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i80 s := (step_i80_done s h.live hz).symm
    have H : At e t 82 s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
    obtain ⟨s85,eq82⟩ : ∃ b, b = step i82 t := ⟨_,rfl⟩
    obtain ⟨H85,set82,keep82⟩ := i82Write H eq82
    obtain ⟨s88,eq85⟩ : ∃ b, b = step i85 s85 := ⟨_,rfl⟩
    obtain ⟨H88,set85,keep85⟩ := i85Write H85 eq85
    obtain ⟨s90,eq88⟩ : ∃ b, b = step zeroStatus s88 := ⟨_,rfl⟩
    obtain ⟨H90,set88,keep88⟩ := i113Write H88 eq88
    have tail := clearLoop he ha hit (size m a) 0 rfl s90 (by rw [H90.memory];exact H90)
      (by rw [keep88 _ (by decide),set85,keep82 _ (by decide)];exact nv)
      (by rw [keep88 _ (by decide),keep85 _ (by decide),set82];exact cu)
      set88 (by rw [keep88 _ (by decide),keep85 _ (by decide),keep82 _ (by decide)];exact out)
      (by rw [H90.memory];exact hload) (by rw [H90.memory,← hk];exact pref)
    have r88 := prepend ha H88 (H88.memory.symm ▸ hload) (op := zeroStatus) rfl (by decide)
      eq88 rfl rfl rfl (items := []) rfl tail
    have r85 := prepend ha H85 (H85.memory.symm ▸ hload) (op := i85) rfl (by decide)
      eq85 rfl rfl rfl (items := []) rfl r88
    have r82 := prepend ha H hload (op := i82) rfl (by decide)
      eq82 rfl rfl rfl (items := []) rfl r85
    rw [loopLog,loopData]
    have first := prepend ha h hload (op := i80) rfl (by decide) ht rfl rfl rfl data r82
    simp only [List.nil_append] at first
    exact first
  | succ rem ih =>
    have hms := h.live
    have hdf := h.direction
    have hrip := h.pc
    have hk_lt : k < flags m a := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hstep := step_i80_iter s hms hnz hdf
    let s1 := X86.step i80 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr 80 := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rsi : s1.regs.get .rsi = addr (curr m a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdi .rsi (by decide),
        regs_set_same, hrsi]
      change BitVec.ofNat 64 (curr m a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (curr m a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rdi : s1.regs.get .rdi = addr (prev m a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (prev m a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (prev m a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have inside : Inside a (prev m a+k) 1 := prevInside lim (by unfold blocks8;omega)
    have src : s.mem.read (addr (curr m a+k)) = m (addr (curr m a+k)) := by
      rcases lim with ⟨_,_,_,_,_,_⟩
      have b : curr m a+k < 2^64 := by unfold blocks8 at *;omega
      apply pref.frame <;> simp only [Within,prevCount,currCount,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt b] <;> unfold blocks8 at * <;> omega
    have hread_src : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (curr m a + k))).zeroExtend 64 := by
      rw [hrsi]
      simp only [Mem.readSize, Size.bytes, Mem.readN]
      rw [src]
      simp [BitVec.zeroExtend]
    have hs1_mem_eq : s1.mem = s.mem.writeSize .b (addr (prev m a + k)) ((m (addr (curr m a + k))).zeroExtend 64) := by
      dsimp [s1]; rw [hstep, hrdi, hread_src]
    have hs1 : At e s1 80 s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc hx
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hsi.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc hx
      · dsimp [s1];rw [hstep];exact h.fp
    have keep : ∀ g, g ≠ .rcx → g ≠ .rdi → g ≠ .rsi → s1.regs.get g = s.regs.get g := by
      intro g hc hd hs
      dsimp [s1];rw [hstep,regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hs.symm]
    have next : Prefix m a (k+1) 0 s1.mem.read := by
      apply pref.copy lim (by unfold blocks8;omega)
      · intro x hx
        have : x = 0 := by omega
        subst x;rw [hs1_mem_eq];exact write_b_read_same _ _ _
      · intro q hq
        rw [hs1_mem_eq]
        apply write_b_read_ne
        intro eq
        have := inside.fits he
        unfold Fits at this
        apply hq
        unfold Within
        rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
    have tail := ih (k+1) (by omega) s1 hs1 hs1_rcx hs1_rdi hs1_rsi
      (by rw [keep _ (by decide) (by decide) (by decide),cu])
      (by rw [keep _ (by decide) (by decide) (by decide),nv])
      (by rw [keep _ (by decide) (by decide) (by decide),out])
      (by rw [hs1_mem_eq];exact preserveImage ha he hload inside _) next
    have data : accessOf i80 s =
        ([⟨false,addr (curr m a+k),1⟩,⟨true,addr (prev m a+k),1⟩] : List DataAccess) := by
      simp [accessOf,dataAccesses,hrsi,hrdi,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i80) rfl (by decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail

def missLog (e : Env) : Log := [(e.base+addr 96,i96),(e.base+addr 101,returnInstr)]

def copyLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 57,(i57 a.preset)) :: (e.base+addr 64,(i64 a.preset)) :: (e.base+addr 71,i71) :: (e.base+addr 74,i74) :: (e.base+addr 77,i77) :: loopLog e m a (flags m a)

def roomLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 35,(i35 a.preset)) :: (e.base+addr 42,(i42 a.preset)) :: (e.base+addr 49,i49) :: (e.base+addr 52,i52) :: (e.base+addr 55,i55) :: if nextOff m a - currOff m a < size m a then missLog e else copyLog e m a

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,(i3 a.preset)) :: (e.base+addr 10,(i10 a.preset)) :: (e.base+addr 17,(i17 a.preset)) :: (e.base+addr 24,i24) :: (e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 33,i33) :: if currOff m a - prevOff m a < flags m a then missLog e else roomLog e m a

def roomData (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.state+validators a.preset),8⟩ :: ⟨false,addr (a.state+head a.preset+160),8⟩ ::
  if nextOff m a - currOff m a < size m a then returnData e else
    ⟨true,addr (prevCount a),8⟩ :: ⟨true,addr (currCount a),8⟩ :: loopData e m a 0 (flags m a)

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+head a.preset),8⟩ :: ⟨false,addr (a.state+head a.preset+16),8⟩ ::
    ⟨false,addr (a.state+head a.preset+24),8⟩ ::
    if currOff m a - prevOff m a < flags m a then returnData e else roomData e m a

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s96 : Cpu) (H96 : At e s96 96 e.cpu.mem) (miss : ¬sufficient m a) :
    Runs e m a s96 (missLog e) (returnData e) := by
  obtain ⟨s101,eq96⟩ : ∃ t, t = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H101,set96,keep96⟩ := i96Write H96 eq96
  have ok : Post m a (s101.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set96,show e.cpu.mem.read = m from funext ha.2.memory];exact postError miss
  have rest := done he ha 101 rfl (by decide) s101 H101 (H101.memory ▸ loaded ha H101) ok
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by change 96 + 5 ≤ 102;decide) eq96 rfl rfl rfl (items := []) rfl rest
  exact run96

set_option maxHeartbeats 5000000 in
private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient m a) (s57 : Cpu) (H57 : At e s57 57 e.cpu.mem)
    (state : s57.regs.get .rdi = addr a.state) (out : s57.regs.get .r10 = addr a.out)
    (pr : s57.regs.get .r8 = addr (prevOff m a)) (cu : s57.regs.get .r9 = addr (currOff m a))
    (nc : s57.regs.get .rcx = addr (flags m a)) (nv : s57.regs.get .rax = addr (size m a)) :
    Runs e m a s57 (copyLog e m a)
      (⟨true,addr (prevCount a),8⟩ :: ⟨true,addr (currCount a),8⟩ :: loopData e m a 0 (flags m a)) := by
  have img57 := loaded ha H57
  obtain ⟨s64,eq57⟩ : ∃ t, t = step (i57 a.preset) s57 := ⟨_,rfl⟩
  have loc57 : s57.regs.get .rdi + addr (head a.preset+8) = addr (prevCount a) := by
    rw [state,← BitVec.ofNat_add];unfold prevCount;rw [Nat.add_assoc]
  have obs57 : accessOf (i57 a.preset) s57 = [⟨true,addr (prevCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset] <;> simpa [addr] using loc57
  have val57 : s57.regs.get .rcx = addr (flags m a) := by rw [nc]
  have inside57 : Inside a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have regs57 : s64.regs = s57.regs := by rw [eq57,i57Step _ H57.live];rfl
  have H64 : At e s64 64 s64.mem := by
    rw [eq57,i57Step _ H57.live]
    exact ⟨H57.live,by rw [Cpu.setRip_rip,H57.pc,BitVec.add_assoc];rfl,rfl,H57.regs,H57.direction,H57.fp⟩
  have mem57 : s64.mem = s57.mem.writeSize .q (addr (prevCount a)) (addr (flags m a)) := by
    rw [eq57,i57Step _ H57.live,loc57,val57];rfl
  obtain ⟨img64,w57⟩ := write ha img57 (prevCount a) (flags m a) (inside57.fits he)
    (ParticipationFlagUpdates.u64At_lt ..) inside57.wr
  rw [← mem57] at img64 w57
  obtain ⟨s71,eq64⟩ : ∃ t, t = step (i64 a.preset) s64 := ⟨_,rfl⟩
  have loc64 : s64.regs.get .rdi + addr (head a.preset+24) = addr (currCount a) := by
    rw [regs57,state,← BitVec.ofNat_add];unfold currCount;rw [Nat.add_assoc]
  have obs64 : accessOf (i64 a.preset) s64 = [⟨true,addr (currCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i64,Ea.addr,Ea.offset] <;> simpa [addr] using loc64
  have val64 : s64.regs.get .rax = addr (size m a) := by rw [regs57,nv]
  have inside64 : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  have regs64 : s71.regs = s64.regs := by rw [eq64,i64Step _ H64.live];rfl
  have H71 : At e s71 71 s71.mem := by
    rw [eq64,i64Step _ H64.live]
    exact ⟨H64.live,by rw [Cpu.setRip_rip,H64.pc,BitVec.add_assoc];rfl,rfl,H64.regs,H64.direction,H64.fp⟩
  have mem64 : s71.mem = s64.mem.writeSize .q (addr (currCount a)) (addr (size m a)) := by
    rw [eq64,i64Step _ H64.live,loc64,val64];rfl
  obtain ⟨img71,w64⟩ := write ha img64 (currCount a) (size m a) (inside64.fits he)
    (ParticipationFlagUpdates.u64At_lt ..) inside64.wr
  rw [← mem64] at img71 w64
  obtain ⟨s74,eq71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H74,set71,keep71⟩ := i71Write H71 eq71
  obtain ⟨s77,eq74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H77,set74,keep74⟩ := i74Write H74 eq74
  obtain ⟨s80,eq77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
  obtain ⟨H80,set77,keep77⟩ := i77Write H77 eq77
  rw [H57.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w57
  have pref := start he w57 w64
  have dst : s80.regs.get .rdi = addr (prev m a) := by
    rw [keep77 _ (by decide),set74,keep71 _ (by decide),keep71 _ (by decide),
      regs64,regs57,state,pr,← BitVec.ofNat_add];rfl
  have src : s77.regs.get .r9 = addr (curr m a) := by
    rw [keep74 _ (by decide),set71,regs64,regs57,state,cu,BitVec.add_comm,← BitVec.ofNat_add];rfl
  have tail := copyLoop he ha hit (flags m a) 0 rfl s80 (by rw [H80.memory];exact H80)
    (by rw [keep77 _ (by decide),keep74 _ (by decide),keep71 _ (by decide),regs64,regs57,nc])
    dst (by rw [set77];exact src) (by rw [keep77 _ (by decide),src])
    (by rw [keep77 _ (by decide),keep74 _ (by decide),keep71 _ (by decide),regs64,regs57,nv])
    (by rw [keep77 _ (by decide),keep74 _ (by decide),keep71 _ (by decide),regs64,regs57,out])
    (by rw [H80.memory];exact img71) (by rw [H80.memory];exact pref)
  have run77 := prepend ha H77 (H77.memory.symm ▸ img71) (op := i77) rfl (by change 77+3 ≤ 102;decide) eq77 rfl rfl rfl (items := []) rfl tail
  have run74 := prepend ha H74 (H74.memory.symm ▸ img71) (op := i74) rfl (by change 74+3 ≤ 102;decide) eq74 rfl rfl rfl (items := []) rfl run77
  have run71 := prepend ha H71 img71 (op := i71) rfl (by change 71+3 ≤ 102;decide) eq71 rfl rfl rfl (items := []) rfl run74
  have run64 := prepend ha H64 img64 (op := (i64 a.preset)) rfl (by change 64+7 ≤ 102;decide) eq64 rfl rfl rfl obs64 run71
  have run57 := prepend ha H57 img57 (op := (i57 a.preset)) rfl (by change 57+7 ≤ 102;decide) eq57 rfl rfl rfl obs57 run64
  simp only [List.nil_append,List.cons_append] at run57
  exact run57

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList,EpochReset.argsList])
  have out : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList,EpochReset.argsList])
  have h1 := he.order
  have h2 : currOff m a ≤ nextOff m a := by have := he.used;omega
  unfold trace accesses
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  obtain ⟨s10,eq3⟩ : ∃ t, t = step (i3 a.preset) s3 := ⟨_,rfl⟩
  obtain ⟨H10,set3,keep3⟩ := i3Write a.preset H3 eq3
  have ptr3 : s3.regs.get .rdi = addr a.state := by rw [keep0 .rdi (by decide), state]
  have loc3 : s3.regs.get .rdi + addr (head a.preset) = addr (a.state+head a.preset) := by
    rw [ptr3,← BitVec.ofNat_add] <;> simp only [Nat.add_assoc]
  have load3 : s3.mem.readSize .q (s3.regs.get .rdi + addr (head a.preset)) = addr (prevOff m a) := by
    rw [loc3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Inside a (a.state+head a.preset) 8).fits he)
  have obs3 : accessOf (i3 a.preset) s3 = [⟨false,addr (a.state+head a.preset),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset] <;> simpa [addr] using loc3
  obtain ⟨s17,eq10⟩ : ∃ t, t = step (i10 a.preset) s10 := ⟨_,rfl⟩
  obtain ⟨H17,set10,keep10⟩ := i10Write a.preset H10 eq10
  have ptr10 : s10.regs.get .rdi = addr a.state := by rw [keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have loc10 : s10.regs.get .rdi + addr (head a.preset+16) = addr (a.state+head a.preset+16) := by
    rw [ptr10,← BitVec.ofNat_add] <;> simp only [Nat.add_assoc]
  have load10 : s10.mem.readSize .q (s10.regs.get .rdi + addr (head a.preset+16)) = addr (currOff m a) := by
    rw [loc10,H10.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Inside a (a.state+head a.preset+16) 8).fits he)
  have obs10 : accessOf (i10 a.preset) s10 = [⟨false,addr (a.state+head a.preset+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset] <;> simpa [addr] using loc10
  obtain ⟨s24,eq17⟩ : ∃ t, t = step (i17 a.preset) s17 := ⟨_,rfl⟩
  obtain ⟨H24,set17,keep17⟩ := i17Write a.preset H17 eq17
  have ptr17 : s17.regs.get .rdi = addr a.state := by rw [keep10 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have loc17 : s17.regs.get .rdi + addr (head a.preset+24) = addr (a.state+head a.preset+24) := by
    rw [ptr17,← BitVec.ofNat_add] <;> simp only [Nat.add_assoc]
  have load17 : s17.mem.readSize .q (s17.regs.get .rdi + addr (head a.preset+24)) = addr (flags m a) := by
    rw [loc17,H17.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Inside a (a.state+head a.preset+24) 8).fits he)
  have obs17 : accessOf (i17 a.preset) s17 = [⟨false,addr (a.state+head a.preset+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset] <;> simpa [addr] using loc17
  obtain ⟨s27,eq24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  obtain ⟨H27,set24,keep24⟩ := i24Write H24 eq24
  obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  obtain ⟨H30,set27,keep27⟩ := i27Write H27 eq27
  obtain ⟨s33,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,regs30,flags30⟩ := i30Write H30 eq30
  obtain ⟨s35,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have pr : s24.regs.get .r8 = addr (prevOff m a) := by
    rw [keep17 _ (by decide),keep10 _ (by decide),set3,load3]
  have cu : s24.regs.get .r9 = addr (currOff m a) := by rw [keep17 _ (by decide),set10,load10]
  have nc : s24.regs.get .rcx = addr (flags m a) := by rw [set17,load17]
  have left : s30.regs.get .rdx = addr (currOff m a - prevOff m a) := by
    rw [set27,set24,cu,keep24 _ (by decide),pr,subNat h1]
  have right : s30.regs.get .rcx = addr (flags m a) := by rw [keep27 _ (by decide),keep24 _ (by decide),nc]
  have ub0 : currOff m a - prevOff m a < 2^64 := by have : currOff m a < 2^64 := ParticipationFlagUpdates.u64At_lt ..;omega
  obtain ⟨H35,regs33⟩ := jump33 ha H33 eq33 (currOff m a - prevOff m a < flags m a) (by
    rw [flags30]
    change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [ccBelow,left,right]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ub0,
      Nat.mod_eq_of_lt (show flags m a < 2^64 from ParticipationFlagUpdates.u64At_lt ..)])
  by_cases b0 : currOff m a - prevOff m a < flags m a
  · rw [ite_eq_left b0] at H35
    simp only [ite_eq_left b0]
    have rest := miss he ha s35 H35 (by unfold sufficient;omega)
    have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by change 33 + 2 ≤ 102;decide) eq33 rfl rfl rfl (items := []) rfl rest
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 102;decide) eq30 rfl rfl rfl (items := []) rfl run33
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 3 ≤ 102;decide) eq27 rfl rfl rfl (items := []) rfl run30
    have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 3 ≤ 102;decide) eq24 rfl rfl rfl (items := []) rfl run27
    have run17 := prepend ha H17 (loaded ha H17) (op := (i17 a.preset)) rfl (by change 17 + 7 ≤ 102;decide) eq17 rfl rfl rfl obs17 run24
    have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.preset)) rfl (by change 10 + 7 ≤ 102;decide) eq10 rfl rfl rfl obs10 run17
    have run3 := prepend ha H3 (loaded ha H3) (op := (i3 a.preset)) rfl (by change 3 + 7 ≤ 102;decide) eq3 rfl rfl rfl obs3 run10
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 102;decide) eq0 rfl rfl rfl (items := []) rfl run3
    exact run0
  rw [ite_eq_right b0] at H35
  simp only [ite_eq_right b0]
  unfold roomLog roomData
  obtain ⟨s42,eq35⟩ : ∃ t, t = step (i35 a.preset) s35 := ⟨_,rfl⟩
  obtain ⟨H42,set35,keep35⟩ := i35Write a.preset H35 eq35
  have ptr35 : s35.regs.get .rdi = addr a.state := by rw [regs33, regs30, keep27 .rdi (by decide), keep24 .rdi (by decide), keep17 .rdi (by decide), keep10 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have loc35 : s35.regs.get .rdi + addr (validators a.preset) = addr (a.state+validators a.preset) := by
    rw [ptr35,← BitVec.ofNat_add] <;> simp only [Nat.add_assoc]
  have load35 : s35.mem.readSize .q (s35.regs.get .rdi + addr (validators a.preset)) = addr (size m a) := by
    rw [loc35,H35.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((validatorInside he : Inside a (a.state+validators a.preset) 8).fits he)
  have obs35 : accessOf (i35 a.preset) s35 = [⟨false,addr (a.state+validators a.preset),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset] <;> simpa [addr] using loc35
  obtain ⟨s49,eq42⟩ : ∃ t, t = step (i42 a.preset) s42 := ⟨_,rfl⟩
  obtain ⟨H49,set42,keep42⟩ := i42Write a.preset H42 eq42
  have ptr42 : s42.regs.get .rdi = addr a.state := by rw [keep35 .rdi (by decide), regs33, regs30, keep27 .rdi (by decide), keep24 .rdi (by decide), keep17 .rdi (by decide), keep10 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have loc42 : s42.regs.get .rdi + addr (head a.preset+160) = addr (a.state+head a.preset+160) := by
    rw [ptr42,← BitVec.ofNat_add] <;> simp only [Nat.add_assoc]
  have load42 : s42.mem.readSize .q (s42.regs.get .rdi + addr (head a.preset+160)) = addr (nextOff m a) := by
    rw [loc42,H42.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Inside a (a.state+head a.preset+160) 8).fits he)
  have obs42 : accessOf (i42 a.preset) s42 = [⟨false,addr (a.state+head a.preset+160),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i42,Ea.addr,Ea.offset] <;> simpa [addr] using loc42
  obtain ⟨s52,eq49⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
  obtain ⟨H52,set49,keep49⟩ := i49Write H49 eq49
  obtain ⟨s55,eq52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  obtain ⟨H55,regs52,flags52⟩ := i52Write H52 eq52
  obtain ⟨s57,eq55⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  have nv : s42.regs.get .rax = addr (size m a) := by rw [set35,load35]
  have c49 : s49.regs.get .r9 = addr (currOff m a) := by rw [keep42 .r9 (by decide), keep35 .r9 (by decide), regs33, regs30, keep27 .r9 (by decide), keep24 .r9 (by decide), cu]
  have left2 : s52.regs.get .rdx = addr (nextOff m a - currOff m a) := by
    rw [set49,set42,load42,c49,subNat h2]
  have right2 : s52.regs.get .rax = addr (size m a) := by rw [keep49 _ (by decide),keep42 _ (by decide),nv]
  have ub1 : nextOff m a - currOff m a < 2^64 := by have : nextOff m a < 2^64 := ParticipationFlagUpdates.u64At_lt ..;omega
  obtain ⟨H57,regs55⟩ := jump55 ha H55 eq55 (nextOff m a - currOff m a < size m a) (by
    rw [flags52]
    change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [ccBelow,left2,right2]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ub1,
      Nat.mod_eq_of_lt (show size m a < 2^64 from ParticipationFlagUpdates.u64At_lt ..)])
  by_cases b1 : nextOff m a - currOff m a < size m a
  · rw [ite_eq_left b1] at H57
    simp only [ite_eq_left b1]
    have rest := miss he ha s57 H57 (by unfold sufficient;omega)
    have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 2 ≤ 102;decide) eq55 rfl rfl rfl (items := []) rfl rest
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 3 ≤ 102;decide) eq52 rfl rfl rfl (items := []) rfl run55
    have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 3 ≤ 102;decide) eq49 rfl rfl rfl (items := []) rfl run52
    have run42 := prepend ha H42 (loaded ha H42) (op := (i42 a.preset)) rfl (by change 42 + 7 ≤ 102;decide) eq42 rfl rfl rfl obs42 run49
    have run35 := prepend ha H35 (loaded ha H35) (op := (i35 a.preset)) rfl (by change 35 + 7 ≤ 102;decide) eq35 rfl rfl rfl obs35 run42
    have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by change 33 + 2 ≤ 102;decide) eq33 rfl rfl rfl (items := []) rfl run35
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 102;decide) eq30 rfl rfl rfl (items := []) rfl run33
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 3 ≤ 102;decide) eq27 rfl rfl rfl (items := []) rfl run30
    have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 3 ≤ 102;decide) eq24 rfl rfl rfl (items := []) rfl run27
    have run17 := prepend ha H17 (loaded ha H17) (op := (i17 a.preset)) rfl (by change 17 + 7 ≤ 102;decide) eq17 rfl rfl rfl obs17 run24
    have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.preset)) rfl (by change 10 + 7 ≤ 102;decide) eq10 rfl rfl rfl obs10 run17
    have run3 := prepend ha H3 (loaded ha H3) (op := (i3 a.preset)) rfl (by change 3 + 7 ≤ 102;decide) eq3 rfl rfl rfl obs3 run10
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 102;decide) eq0 rfl rfl rfl (items := []) rfl run3
    exact run0
  rw [ite_eq_right b1] at H57
  simp only [ite_eq_right b1]
  have state57 : s57.regs.get .rdi = addr a.state := by rw [regs55, regs52, keep49 .rdi (by decide), keep42 .rdi (by decide), keep35 .rdi (by decide), regs33, regs30, keep27 .rdi (by decide), keep24 .rdi (by decide), keep17 .rdi (by decide), keep10 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have set057 : s57.regs.get .r10 = addr a.out := by rw [regs55, regs52, keep49 .r10 (by decide), keep42 .r10 (by decide), keep35 .r10 (by decide), regs33, regs30, keep27 .r10 (by decide), keep24 .r10 (by decide), keep17 .r10 (by decide), keep10 .r10 (by decide), keep3 .r10 (by decide), set0,out]
  have pr57 : s57.regs.get .r8 = addr (prevOff m a) := by rw [regs55, regs52, keep49 .r8 (by decide), keep42 .r8 (by decide), keep35 .r8 (by decide), regs33, regs30, keep27 .r8 (by decide), keep24 .r8 (by decide), pr]
  have cu57 : s57.regs.get .r9 = addr (currOff m a) := by rw [regs55, regs52, keep49 .r9 (by decide), keep42 .r9 (by decide), keep35 .r9 (by decide), regs33, regs30, keep27 .r9 (by decide), keep24 .r9 (by decide), cu]
  have nc57 : s57.regs.get .rcx = addr (flags m a) := by rw [regs55, regs52, keep49 .rcx (by decide), keep42 .rcx (by decide), keep35 .rcx (by decide), regs33, regs30, keep27 .rcx (by decide), keep24 .rcx (by decide), nc]
  have nv57 : s57.regs.get .rax = addr (size m a) := by rw [regs55, regs52, keep49 .rax (by decide), keep42 .rax (by decide), nv]
  have rest := copy he ha (by unfold sufficient;omega) s57 H57 state57 set057 pr57 cu57 nc57 nv57
  have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 2 ≤ 102;decide) eq55 rfl rfl rfl (items := []) rfl rest
  have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 3 ≤ 102;decide) eq52 rfl rfl rfl (items := []) rfl run55
  have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 3 ≤ 102;decide) eq49 rfl rfl rfl (items := []) rfl run52
  have run42 := prepend ha H42 (loaded ha H42) (op := (i42 a.preset)) rfl (by change 42 + 7 ≤ 102;decide) eq42 rfl rfl rfl obs42 run49
  have run35 := prepend ha H35 (loaded ha H35) (op := (i35 a.preset)) rfl (by change 35 + 7 ≤ 102;decide) eq35 rfl rfl rfl obs35 run42
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by change 33 + 2 ≤ 102;decide) eq33 rfl rfl rfl (items := []) rfl run35
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 102;decide) eq30 rfl rfl rfl (items := []) rfl run33
  have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 3 ≤ 102;decide) eq27 rfl rfl rfl (items := []) rfl run30
  have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 3 ≤ 102;decide) eq24 rfl rfl rfl (items := []) rfl run27
  have run17 := prepend ha H17 (loaded ha H17) (op := (i17 a.preset)) rfl (by change 17 + 7 ≤ 102;decide) eq17 rfl rfl rfl obs17 run24
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.preset)) rfl (by change 10 + 7 ≤ 102;decide) eq10 rfl rfl rfl obs10 run17
  have run3 := prepend ha H3 (loaded ha H3) (op := (i3 a.preset)) rfl (by change 3 + 7 ≤ 102;decide) eq3 rfl rfl rfl obs3 run10
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 102;decide) eq0 rfl rfl rfl (items := []) rfl run3
  exact run0

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    (∃ q, Writable a q ∧ x = ⟨true,q,1⟩) ∨ (∃ q, Readable a q ∧ x = ⟨false,q,1⟩) ∨
    (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩) ∨
    (∃ p, (p = a.out ∨ Inside a p 8) ∧ x = ⟨true,addr p,8⟩)

private def Good (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) := by
  have ret : Good e a (returnData e) := fun _ h => Or.inl (List.mem_singleton.mp h)
  have inside {x : Nat} (h : Inside a x 1) : Readable a (addr x) := by
    simpa only [BitVec.add_zero,show addr 0 = 0#64 from rfl] using h.atByte he (by decide : 0 < 1)
  have clear (hit : Bounds m a) (k n : Nat) (lim : k+n = size m a) :
      Good e a (clearData e m a k n) := by
    induction n generalizing k with
    | zero =>
      intro x hx
      rw [clearData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;right;right;exact ⟨_,.inl rfl,rfl⟩
      exact ret x hx
    | succ n ih =>
      intro x hx
      rw [clearData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;left
        exact ⟨_,.inr (inside (currInside hit (.inr (by unfold blocks8;omega)))),rfl⟩
      exact ih (k+1) (by omega) x hx
  have loop (hit : Bounds m a) (k n : Nat) (lim : k+n = flags m a) :
      Good e a (loopData e m a k n) := by
    induction n generalizing k with
    | zero => exact clear hit 0 _ (Nat.zero_add _)
    | succ n ih =>
      intro x hx
      rw [loopData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;left
        exact ⟨_,inside (currInside hit (.inl (by unfold blocks8;omega))),rfl⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · right;left
        exact ⟨_,.inr (inside (prevInside hit (by unfold blocks8;omega))),rfl⟩
      exact ih (k+1) (by omega) x hx
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
  · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
  · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
  split at hx
  · exact ret x hx
  · next pr =>
    simp only [roomData,List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · right;right;right;left;exact ⟨_,validatorInside he,rfl⟩
    · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
    split at hx
    · exact ret x hx
    · next cu =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · right;right;right;right;exact ⟨_,.inr (fixedInside he (by unfold prevCount;omega)),rfl⟩
      · right;right;right;right;exact ⟨_,.inr (fixedInside he (by unfold currCount;omega)),rfl⟩
      exact loop (bounds he (by unfold sufficient;omega)) 0 _ (Nat.zero_add _) _ hx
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
  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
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
    exact fit.atByte he (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rcases fit with rfl|fit
    · exact Or.inl (within_of_add he.outFits (List.mem_range.mp hj))
    · exact Or.inr (fit.atByte he (List.mem_range.mp hj))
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
  have cl (n : Nat) : (clearLog e n).length = n+3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [clearLog,List.length_cons,ih]
  have len (n : Nat) : (loopLog e m a n).length = n+7+size m a := by
    induction n with
    | zero => simp only [loopLog,List.length_cons,cl];omega
    | succ n ih => simp only [loopLog,List.length_cons,ih];omega
  constructor
  · by_cases b : currOff m a - prevOff m a < flags m a <;>
      by_cases c : nextOff m a - currOff m a < size m a <;>
      simp only [trace,b,c,ite_true,ite_false,roomLog,missLog,copyLog,len,List.length_cons,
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
    fun q hq _ _ => hs.2 q hq, rollback hs.1, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
  obtain ⟨p,c,t,r,n⟩ := sameHeader he (fun q h => hm q h (fun x => x))
  have cd (k i : Nat) : clearData e₁ m₁ a k i = clearData e₂ m₂ a k i := by
    induction i generalizing k with
    | zero => simp only [clearData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => simp only [clearData,ih,curr,c]
  have data (k i : Nat) : loopData e₁ m₁ a k i = loopData e₂ m₂ a k i := by
    induction i generalizing k with
    | zero => simp only [loopData,cd,n]
    | succ i ih => simp only [loopData,ih,prev,curr,c,p]
  have cl (i : Nat) : clearLog e₁ i = clearLog e₂ i := by
    induction i with
    | zero => simp only [clearLog,hp.1]
    | succ i ih => simp only [clearLog,ih,hp.1]
  have loop (i : Nat) : loopLog e₁ m₁ a i = loopLog e₂ m₂ a i := by
    induction i with
    | zero => simp only [loopLog,cl,n,hp.1]
    | succ i ih => simp only [loopLog,ih,hp.1]
  simp only [trace,accesses,roomData,roomLog,copyLog,missLog,loop,data,p,c,t,r,n,
    returnData,hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial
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

abbrev ControlTrace : Prop := Lantern.Reference.ParticipationFlagUpdates.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,0x20038,0x24000,0x28000,0x30000,0x3000,1928,8⟩
  let mem : Mem := (((mkCodeMem base (imageBytes .minimal)).write 0x21b81 32).write 0x21b91 32).write 0x21c21 32
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.config)).set .rdx
      (addr args.scratch)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    · constructor <;> (try simp only [Fits,Apart]) <;> decide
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
    · intro i hi; simp only [argsList,EpochReset.argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0x3000 p)
        unfold Within
        omega
      · change ¬(Within 0x30000 8 p ∨ Within 0x20038 0x3000 p); unfold Within; omega
    · intro p hp
      change (Within 0x30000 8 p ∨ Within 0x20038 0x3000 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_process_participation_flag_updates

namespace Lantern.X86_64.lantern_process_participation_flag_updates

abbrev machine := Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.stepBound

theorem equal : Lantern.Reference.ParticipationFlagUpdates.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.equal

theorem publicTrace : Lantern.Reference.ParticipationFlagUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ParticipationFlagUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_process_participation_flag_updates.controlTrace

end Lantern.X86_64.lantern_process_participation_flag_updates
