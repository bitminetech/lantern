import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ParticipationRecordUpdates
import LanternModels.X86_64.lantern_process_participation_record_updatesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_process_participation_record_updates

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ParticipationRecordUpdates Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_process_participation_record_updates.bytes0
  | .minimal => lantern_process_participation_record_updates.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 24+5*count _m a+span _m a

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .r10) (.reg .rcx), 3⟩
private def i3 (p : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := addr (head p) }), 7⟩
private def i10 (p : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := addr (head p+16) }), 7⟩
private def i17 (p : Preset) : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := addr (head p+24) }), 7⟩
private def i24 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r9), 3⟩
private def i27 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
private def i30 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i33 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩
private def i38 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i41 : Instr := ⟨.jcc .e 15, 2⟩
private def i43 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rsi }), 3⟩
private def i46 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r11), 3⟩
private def i49 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩
private def i52 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i56 : Instr := ⟨.jcc .ne (-15), 2⟩
private def i58 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
private def i61 : Instr := ⟨.jcc .b 38, 2⟩
private def i63 (p : Preset) : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, disp := addr (head p+24) }), 7⟩
private def i70 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := addr (head p+8) }) (.reg .r11), 7⟩
private def i77 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := addr (head p+24) }) (.reg .rcx), 7⟩
private def i84 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩
private def i87 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩
private def i90 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev i93 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private def i97 : Instr := ⟨.mov .q (.mem { base := some .r10 }) (.reg .rax), 3⟩
private def i101 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x49, 0x89, 0xca]),
   (3, (i3 p), if p = .mainnet then [0x4c, 0x8b, 0x87, 0x48, 0x01, 0x29, 0x00] else [0x4c, 0x8b, 0x87, 0x48, 0x1b, 0x00, 0x00]),
   (10, (i10 p), if p = .mainnet then [0x4c, 0x8b, 0x8f, 0x58, 0x01, 0x29, 0x00] else [0x4c, 0x8b, 0x8f, 0x58, 0x1b, 0x00, 0x00]),
   (17, (i17 p), if p = .mainnet then [0x48, 0x8b, 0x8f, 0x60, 0x01, 0x29, 0x00] else [0x48, 0x8b, 0x8f, 0x60, 0x1b, 0x00, 0x00]),
   (24, i24, [0x4c, 0x89, 0xca]),
   (27, i27, [0x4c, 0x29, 0xc2]),
   (30, i30, [0x49, 0x01, 0xf9]),
   (33, i33, [0x4c, 0x89, 0xce]),
   (36, zeroStatus, [0x31, 0xc0]),
   (38, i38, [0x48, 0x85, 0xc9]),
   (41, i41, [0x74, 0x0f]),
   (43, i43, [0x4c, 0x8b, 0x1e]),
   (46, i46, [0x4c, 0x01, 0xde]),
   (49, i49, [0x4c, 0x01, 0xd8]),
   (52, i52, [0x48, 0x83, 0xe9, 0x01]),
   (56, i56, [0x75, 0xf1]),
   (58, i58, [0x48, 0x39, 0xc2]),
   (61, i61, [0x72, 0x26]),
   (63, (i63 p), if p = .mainnet then [0x4c, 0x8b, 0x9f, 0x60, 0x01, 0x29, 0x00] else [0x4c, 0x8b, 0x9f, 0x60, 0x1b, 0x00, 0x00]),
   (70, (i70 p), if p = .mainnet then [0x4c, 0x89, 0x9f, 0x50, 0x01, 0x29, 0x00] else [0x4c, 0x89, 0x9f, 0x50, 0x1b, 0x00, 0x00]),
   (77, (i77 p), if p = .mainnet then [0x48, 0x89, 0x8f, 0x60, 0x01, 0x29, 0x00] else [0x48, 0x89, 0x8f, 0x60, 0x1b, 0x00, 0x00]),
   (84, i84, [0x4c, 0x01, 0xc7]),
   (87, i87, [0x4c, 0x89, 0xce]),
   (90, i90, [0x48, 0x89, 0xc1]),
   (93, i93, [0xf3, 0xa4]),
   (95, zeroStatus, [0x31, 0xc0]),
   (97, i97, [0x49, 0x89, 0x02]),
   (100, returnInstr, [0xc3]),
   (101, i101, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (106, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 107 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
    (fits : i + op.len ≤ 107) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 107)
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i63Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i63 p) s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .rdi + addr (head p+24)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i63Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i63 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+24))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = (s.setReg .q .rsi (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .r9) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i87Step {s : Cpu} (h : s.ms = none) :
    X86.step i87 s = (s.setReg .q .rsi (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i87,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i87Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i87 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .r9) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i87Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i90Step {s : Cpu} (h : s.ms = none) :
    X86.step i90 s = (s.setReg .q .rcx (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .rax) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i90Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i30Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (s.regs.get .r11) s.flags)).setReg .q .rsi (s.regs.get .rsi + s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i46Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + s.regs.get .r11) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i46Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i49Step {s : Cpu} (h : s.ms = none) :
    X86.step i49 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i49Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r11) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i49Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i84Step {s : Cpu} (h : s.ms = none) :
    X86.step i84 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .r8) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i84Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i84 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .r8) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i84Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i43Step {s : Cpu} (h : s.ms = none) :
    X86.step i43 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i43Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i43Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) 1 s.flags)).setReg .q .rcx (s.regs.get .rcx - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i52Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i52Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i101Step {s : Cpu} (h : s.ms = none) :
    X86.step i101 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i101,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i101Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i101 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i101Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,BitVec.and_self,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx) s.undefBit.1 s.flags)).flags := by
  rw [hb,i38Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i58Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump41 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 41 e.cpu.mem) (ht : t = step i41 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 58 else 43) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 43 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 58 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨58,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 58 else e.base+addr 43} := by
    rw [ht,i41,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump56 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 56 e.cpu.mem) (ht : t = step i56 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 43 else 58) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 58 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-15) = e.base + addr 43 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-15)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨43,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 43 else e.base+addr 58} := by
    rw [ht,i56,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump61 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 61 e.cpu.mem) (ht : t = step i61 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 101 else 63) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 63 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (38) = e.base + addr 101 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (38)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨101,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 101 else e.base+addr 63} := by
    rw [ht,i61,step_jcc .b _ h.live (fun _ => canon)]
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem step_i93_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i93 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i93_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i93 s = { s with rip := s.rip + 2#64 } := by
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

private theorem i70Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i70 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+8)) (s.regs.get .r11)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i77Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i77 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+24)) (s.regs.get .rcx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i97Step {s : Cpu} (h : s.ms = none) :
    X86.step i97 s = (s.writeMem .q (s.regs.get .r10) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i97,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def loopLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 93,i93),(e.base+addr 95,zeroStatus),(e.base+addr 97,i97),(e.base+addr 100,returnInstr)]
  | n+1 => (e.base+addr 93,i93)::loopLog e n

def loopData (e : Env) (m : Memory) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => ⟨true,addr a.out,8⟩ :: returnData e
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

private theorem copyLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient m a) (rem k : Nat) (hsum : rem+k = span m a)
    (s : Cpu) (h : At e s 93 s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrdi : s.regs.get .rdi = addr (prev m a+k))
    (hrsi : s.regs.get .rsi = addr (curr m a+k))
    (out : s.regs.get .r10 = addr a.out)
    (hload : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (pref : Prefix m a k s.mem.read) :
    Runs e m a s (loopLog e rem) (loopData e m a k rem) := by
  have lim := bounds he hit
  have hn_lt := spanBound he
  induction rem generalizing k s with
  | zero =>
    have hk : k = span m a := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i93 s = [] := by simp [accessOf,dataAccesses,hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i93 s := (step_i93_done s h.live hz).symm
    have H : At e t 95 s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
    obtain ⟨u,eq95⟩ : ∃ b, b = step zeroStatus t := ⟨_,rfl⟩
    obtain ⟨U,set95,keep95⟩ := i113Write H eq95
    let b := step i97 u
    have v : u.regs.get .rax = 0 := set95
    have loc : u.regs.get .r10 = addr a.out := by rw [keep95 _ (by decide)];exact out
    have B : At e b 100 (s.mem.writeSize .q (addr a.out) 0) := by
      dsimp [b];rw [i97Step U.live,loc,v]
      exact ⟨U.live,by rw [Cpu.setRip_rip,U.pc,BitVec.add_assoc];rfl,
        by change u.mem.writeSize _ _ _ = _;rw [U.memory];rfl,U.regs,U.direction,U.fp⟩
    obtain ⟨img,w⟩ := write ha hload a.out 0 he.outFits (by decide) (fun _ h => .inl h)
    have z : b.regs.get .rax = 0 := by dsimp [b];rw [i97Step U.live];exact v
    have last := done he ha 100 rfl (by decide) b B img (by
      rw [z];exact pref.finish he hit hk w)
    have obs : accessOf i97 u = [⟨true,addr a.out,8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i97,Ea.addr,Ea.offset,loc]
    have tail := prepend ha U (U.memory.symm ▸ hload) (op := i97) rfl (by decide)
      (show b = _ from rfl) rfl rfl rfl obs last
    have ret := prepend ha H hload (op := zeroStatus) rfl (by decide) eq95 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h hload (op := i93) rfl (by decide) ht rfl rfl rfl data ret
  | succ rem ih =>
    have hms := h.live
    have hdf := h.direction
    have hrip := h.pc
    have hk_lt : k < span m a := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hstep := step_i93_iter s hms hnz hdf
    let s1 := X86.step i93 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr 93 := by dsimp [s1]; rw [hstep]; exact hrip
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
      rcases lim with ⟨_,_,_,_,_⟩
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
    have hs1 : At e s1 93 s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc hx h11
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hsi.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc hx h11
      · dsimp [s1];rw [hstep];exact h.fp
    have keep : ∀ g, g ≠ .rcx → g ≠ .rdi → g ≠ .rsi → s1.regs.get g = s.regs.get g := by
      intro g hc hd hs
      dsimp [s1];rw [hstep,regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hs.symm]
    have next : Prefix m a (k+1) s1.mem.read := by
      apply pref.copy lim (by unfold blocks8;omega)
      · intro x hx
        have : x = 0 := by omega
        subst x
        simp only [Nat.add_zero,hs1_mem_eq,write_b_read_same]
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
      (by rw [keep _ (by decide) (by decide) (by decide),out])
      (by rw [hs1_mem_eq];exact preserveImage ha he hload inside _) next
    have data : accessOf i93 s =
        ([⟨false,addr (curr m a+k),1⟩,⟨true,addr (prev m a+k),1⟩] : List DataAccess) := by
      simp [accessOf,dataAccesses,hrsi,hrdi,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i93) rfl (by decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail

def missLog (e : Env) : Log := [(e.base+addr 101,i101),(e.base+addr 106,returnInstr)]

def copyLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 63,(i63 a.preset)) :: (e.base+addr 70,(i70 a.preset)) :: (e.base+addr 77,(i77 a.preset)) :: (e.base+addr 84,i84) :: (e.base+addr 87,i87) :: (e.base+addr 90,i90) :: loopLog e (span m a)

def roomLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 58,i58) :: (e.base+addr 61,i61) :: if currOff m a - prevOff m a < span m a then missLog e else copyLog e m a

def scanLog (e : Env) (m : Memory) (a : Args) : Nat → Log
  | 0 => roomLog e m a
  | n+1 => (e.base+addr 43,i43) :: (e.base+addr 46,i46) :: (e.base+addr 49,i49) :: (e.base+addr 52,i52) :: (e.base+addr 56,i56) :: scanLog e m a n

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,(i3 a.preset)) :: (e.base+addr 10,(i10 a.preset)) :: (e.base+addr 17,(i17 a.preset)) :: (e.base+addr 24,i24) :: (e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 33,i33) :: (e.base+addr 36,zeroStatus) :: (e.base+addr 38,i38) :: (e.base+addr 41,i41) :: scanLog e m a (count m a)

def roomData (e : Env) (m : Memory) (a : Args) :=
  if currOff m a - prevOff m a < span m a then returnData e else
    ⟨false,addr (currCount a),8⟩ :: ⟨true,addr (prevCount a),8⟩ :: ⟨true,addr (currCount a),8⟩ ::
      loopData e m a 0 (span m a)

def scanData (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => roomData e m a
  | n+1 => ⟨false,addr (curr m a+pos m a i),8⟩ :: scanData e m a (i+1) n

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+head a.preset),8⟩ :: ⟨false,addr (a.state+head a.preset+16),8⟩ ::
    ⟨false,addr (a.state+head a.preset+24),8⟩ :: scanData e m a 0 (count m a)

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s101 : Cpu) (H101 : At e s101 101 e.cpu.mem) (miss : ¬sufficient m a) :
    Runs e m a s101 (missLog e) (returnData e) := by
  obtain ⟨s106,eq101⟩ : ∃ t, t = step i101 s101 := ⟨_,rfl⟩
  obtain ⟨H106,set101,keep101⟩ := i101Write H101 eq101
  have ok : Post m a (s106.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set101,show e.cpu.mem.read = m from funext ha.2.memory];exact postError miss
  have rest := done he ha 106 rfl (by decide) s106 H106 (H106.memory ▸ loaded ha H106) ok
  have run101 := prepend ha H101 (loaded ha H101) (op := i101) rfl (by change 101 + 5 ≤ 107;decide) eq101 rfl rfl rfl (items := []) rfl rest
  exact run101

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient m a) (s63 : Cpu) (H63 : At e s63 63 e.cpu.mem)
    (state : s63.regs.get .rdi = addr a.state) (out : s63.regs.get .r10 = addr a.out)
    (pr : s63.regs.get .r8 = addr (prevOff m a)) (cu : s63.regs.get .r9 = addr (curr m a))
    (nc : s63.regs.get .rcx = 0) (nv : s63.regs.get .rax = addr (span m a)) :
    Runs e m a s63 (copyLog e m a)
      (⟨false,addr (currCount a),8⟩ :: ⟨true,addr (prevCount a),8⟩ ::
       ⟨true,addr (currCount a),8⟩ :: loopData e m a 0 (span m a)) := by
  obtain ⟨s70,eq63⟩ : ∃ t, t = step (i63 a.preset) s63 := ⟨_,rfl⟩
  obtain ⟨H70,set63,keep63⟩ := i63Write a.preset H63 eq63
  have loc63 : s63.regs.get .rdi + addr (head a.preset+24) = addr (currCount a) := by
    rw [state,← BitVec.ofNat_add];unfold currCount;rw [Nat.add_assoc]
  have inside : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  have load63 : s70.regs.get .r11 = addr (count m a) := by
    rw [set63,loc63,H63.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (inside.fits he)
  have obs63 : accessOf (i63 a.preset) s63 = [⟨false,addr (currCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i63,Ea.addr,Ea.offset] <;> simpa [addr] using loc63
  have img70 := loaded ha H70
  obtain ⟨s77,eq70⟩ : ∃ t, t = step (i70 a.preset) s70 := ⟨_,rfl⟩
  have loc70 : s70.regs.get .rdi + addr (head a.preset+8) = addr (prevCount a) := by
    rw [keep63 _ (by decide),state,← BitVec.ofNat_add];unfold prevCount;rw [Nat.add_assoc]
  have obs70 : accessOf (i70 a.preset) s70 = [⟨true,addr (prevCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset] <;> simpa [addr] using loc70
  have val70 : s70.regs.get .r11 = addr (count m a) := by rw [load63] <;> rfl
  have inside70 : Inside a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have regs70 : s77.regs = s70.regs := by rw [eq70,i70Step _ H70.live];rfl
  have H77 : At e s77 77 s77.mem := by
    rw [eq70,i70Step _ H70.live]
    exact ⟨H70.live,by rw [Cpu.setRip_rip,H70.pc,BitVec.add_assoc];rfl,rfl,H70.regs,H70.direction,H70.fp⟩
  have mem70 : s77.mem = s70.mem.writeSize .q (addr (prevCount a)) (addr (count m a)) := by
    rw [eq70,i70Step _ H70.live,loc70,val70];rfl
  obtain ⟨img77,w70⟩ := write ha img70 (prevCount a) (count m a) (inside70.fits he)
    (ParticipationRecordUpdates.u64At_lt ..) inside70.wr
  rw [← mem70] at img77 w70
  obtain ⟨s84,eq77⟩ : ∃ t, t = step (i77 a.preset) s77 := ⟨_,rfl⟩
  have loc77 : s77.regs.get .rdi + addr (head a.preset+24) = addr (currCount a) := by
    rw [regs70,keep63 _ (by decide),state,← BitVec.ofNat_add];unfold currCount;rw [Nat.add_assoc]
  have obs77 : accessOf (i77 a.preset) s77 = [⟨true,addr (currCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset] <;> simpa [addr] using loc77
  have val77 : s77.regs.get .rcx = addr (0) := by rw [regs70,keep63 _ (by decide),nc] <;> rfl
  have inside77 : Inside a (currCount a) 8 := fixedInside he (by unfold currCount;omega)
  have regs77 : s84.regs = s77.regs := by rw [eq77,i77Step _ H77.live];rfl
  have H84 : At e s84 84 s84.mem := by
    rw [eq77,i77Step _ H77.live]
    exact ⟨H77.live,by rw [Cpu.setRip_rip,H77.pc,BitVec.add_assoc];rfl,rfl,H77.regs,H77.direction,H77.fp⟩
  have mem77 : s84.mem = s77.mem.writeSize .q (addr (currCount a)) (addr (0)) := by
    rw [eq77,i77Step _ H77.live,loc77,val77];rfl
  obtain ⟨img84,w77⟩ := write ha img77 (currCount a) (0) (inside77.fits he)
    (by decide) inside77.wr
  rw [← mem77] at img84 w77
  obtain ⟨s87,eq84⟩ : ∃ t, t = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H87,set84,keep84⟩ := i84Write H84 eq84
  obtain ⟨s90,eq87⟩ : ∃ t, t = step i87 s87 := ⟨_,rfl⟩
  obtain ⟨H90,set87,keep87⟩ := i87Write H87 eq87
  obtain ⟨s93,eq90⟩ : ∃ t, t = step i90 s90 := ⟨_,rfl⟩
  obtain ⟨H93,set90,keep90⟩ := i90Write H90 eq90
  rw [H70.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w70
  have pref := start he w70 w77
  have dst : s93.regs.get .rdi = addr (prev m a) := by
    rw [keep90 _ (by decide),keep87 _ (by decide),set84,regs77,regs70,
      keep63 _ (by decide),keep63 _ (by decide),state,pr,← BitVec.ofNat_add];rfl
  have tail := copyLoop he ha hit (span m a) 0 rfl s93 (by rw [H93.memory];exact H93)
    (by rw [set90,keep87 _ (by decide),keep84 _ (by decide),regs77,regs70,keep63 _ (by decide),nv])
    dst (by rw [keep90 _ (by decide),set87,keep84 _ (by decide),regs77,regs70,keep63 _ (by decide),cu];rfl)
    (by rw [keep90 _ (by decide),keep87 _ (by decide),keep84 _ (by decide),regs77,regs70,keep63 _ (by decide),out])
    (by rw [H93.memory];exact img84) (by rw [H93.memory];exact pref)
  have run90 := prepend ha H90 (H90.memory.symm ▸ img84) (op := i90) rfl (by change 90+3 ≤ 107;decide) eq90 rfl rfl rfl (items := []) rfl tail
  have run87 := prepend ha H87 (H87.memory.symm ▸ img84) (op := i87) rfl (by change 87+3 ≤ 107;decide) eq87 rfl rfl rfl (items := []) rfl run90
  have run84 := prepend ha H84 img84 (op := i84) rfl (by change 84+3 ≤ 107;decide) eq84 rfl rfl rfl (items := []) rfl run87
  have run77 := prepend ha H77 img77 (op := (i77 a.preset)) rfl (by change 77+7 ≤ 107;decide) eq77 rfl rfl rfl obs77 run84
  have run70 := prepend ha H70 img70 (op := (i70 a.preset)) rfl (by change 70+7 ≤ 107;decide) eq70 rfl rfl rfl obs70 run77
  have run63 := prepend ha H63 (loaded ha H63) (op := (i63 a.preset)) rfl (by change 63+7 ≤ 107;decide) eq63 rfl rfl rfl obs63 run70
  simp only [List.nil_append,List.cons_append] at run63
  exact run63

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s58 : Cpu) (H58 : At e s58 58 e.cpu.mem)
    (state : s58.regs.get .rdi = addr a.state)
    (out : s58.regs.get .r10 = addr a.out)
    (pr : s58.regs.get .r8 = addr (prevOff m a))
    (cu : s58.regs.get .r9 = addr (curr m a))
    (room : s58.regs.get .rdx = addr (currOff m a - prevOff m a))
    (nc : s58.regs.get .rcx = 0) (nv : s58.regs.get .rax = addr (span m a)) :
    Runs e m a s58 (roomLog e m a) (roomData e m a) := by
  unfold roomLog roomData
  obtain ⟨s61,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  obtain ⟨H61,regs58,flags58⟩ := i58Write H58 eq58
  obtain ⟨s63,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  have ub : currOff m a - prevOff m a < 2^64 := by
    have : currOff m a < 2^64 := ParticipationRecordUpdates.u64At_lt ..
    omega
  obtain ⟨H63,regs61⟩ := jump61 ha H61 eq61 (currOff m a - prevOff m a < span m a) (by
    rw [flags58]
    change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [ccBelow,room,nv]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ub,
      Nat.mod_eq_of_lt (show span m a < 2^64 by have := spanBound he;omega)])
  by_cases bad : currOff m a - prevOff m a < span m a
  · rw [ite_eq_left bad] at H63
    simp only [ite_eq_left bad]
    have rest := miss he ha s63 H63 (by unfold sufficient;omega)
    have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by change 61 + 2 ≤ 107;decide) eq61 rfl rfl rfl (items := []) rfl rest
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 3 ≤ 107;decide) eq58 rfl rfl rfl (items := []) rfl run61
    exact run58
  rw [ite_eq_right bad] at H63
  simp only [ite_eq_right bad]
  have runs : Runs e m a s63 (copyLog e m a)
      (⟨false,addr (currCount a),8⟩ :: ⟨true,addr (prevCount a),8⟩ ::
       ⟨true,addr (currCount a),8⟩ :: loopData e m a 0 (span m a)) := by
    apply copy he ha (by unfold sufficient;omega) _ H63 <;> rw [regs61,regs58] <;> assumption
  have rest := runs
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by change 61 + 2 ≤ 107;decide) eq61 rfl rfl rfl (items := []) rfl rest
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 3 ≤ 107;decide) eq58 rfl rfl rfl (items := []) rfl run61
  exact run58

private theorem scan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (lim : i+(n+1) = count m a)
    (s43 : Cpu) (H43 : At e s43 43 e.cpu.mem)
    (state : s43.regs.get .rdi = addr a.state)
    (out : s43.regs.get .r10 = addr a.out)
    (pr : s43.regs.get .r8 = addr (prevOff m a))
    (cu : s43.regs.get .r9 = addr (curr m a))
    (room : s43.regs.get .rdx = addr (currOff m a - prevOff m a))
    (src : s43.regs.get .rsi = addr (curr m a + pos m a i))
    (acc : s43.regs.get .rax = addr (pos m a i)) (cnt : s43.regs.get .rcx = addr (n+1)) :
    Runs e m a s43 (scanLog e m a (n+1)) (scanData e m a i (n+1)) := by
  induction n using Nat.strongRecOn generalizing i s43 with
  | ind n ih =>
  rw [scanLog,scanData]
  have inside := posInside he (i := i) (by omega)
  obtain ⟨s46,eq43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  obtain ⟨H46,set43,keep43⟩ := i43Write H43 eq43
  obtain ⟨s49,eq46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  obtain ⟨H49,set46,keep46⟩ := i46Write H46 eq46
  obtain ⟨s52,eq49⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
  obtain ⟨H52,set49,keep49⟩ := i49Write H49 eq49
  obtain ⟨s56,eq52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  obtain ⟨H56,set52,keep52⟩ := i52Write H52 eq52
  obtain ⟨s58,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  have val43 : s46.regs.get .r11 = addr (u64At m (curr m a+pos m a i)) := by
    rw [set43,src,H43.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (inside.fits he)
  have obs43 : accessOf i43 s43 = [⟨false,addr (curr m a+pos m a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i43,Ea.addr,Ea.offset,src]
  have pre : s52.regs.get .rcx = addr (n+1) := by
    rw [keep49 _ (by decide),keep46 _ (by decide),keep43 _ (by decide),cnt]
  have dec : addr (n+1) - 1 = addr n := by unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel ..
  have after : s56.regs.get .rcx = addr n := by rw [set52,pre,dec]
  obtain ⟨H58,regs56⟩ := jump56 ha H56 eq56 (addr n ≠ 0) (by
    rw [eq52,i52Step H52.live]
    change Cc.eval .ne (Flags.sub .q (s52.regs.get .rcx) 1 s52.flags) = _
    rw [pre]
    simp only [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q,dec]
    apply Bool.eq_iff_iff.mpr
    simp [Ne])
  have ac : s58.regs.get .rax = addr (pos m a (i+1)) := by
    rw [regs56,keep52 _ (by decide),set49,keep46 _ (by decide),keep43 _ (by decide),
      acc,keep46 _ (by decide),val43,← BitVec.ofNat_add,Lantern.Reference.ParticipationRecordUpdates.next]
  have ptr : s58.regs.get .rsi = addr (curr m a + pos m a (i+1)) := by
    rw [regs56,keep52 _ (by decide),keep49 _ (by decide),set46,keep43 _ (by decide),
      src,val43,← BitVec.ofNat_add,Nat.add_assoc,Lantern.Reference.ParticipationRecordUpdates.next]
  have state58 : s58.regs.get .rdi = addr a.state := by rw [regs56, keep52 .rdi (by decide), keep49 .rdi (by decide), keep46 .rdi (by decide), keep43 .rdi (by decide), state]
  have out58 : s58.regs.get .r10 = addr a.out := by rw [regs56, keep52 .r10 (by decide), keep49 .r10 (by decide), keep46 .r10 (by decide), keep43 .r10 (by decide), out]
  have pr58 : s58.regs.get .r8 = addr (prevOff m a) := by rw [regs56, keep52 .r8 (by decide), keep49 .r8 (by decide), keep46 .r8 (by decide), keep43 .r8 (by decide), pr]
  have cu58 : s58.regs.get .r9 = addr (curr m a) := by rw [regs56, keep52 .r9 (by decide), keep49 .r9 (by decide), keep46 .r9 (by decide), keep43 .r9 (by decide), cu]
  have room58 : s58.regs.get .rdx = addr (currOff m a - prevOff m a) := by rw [regs56, keep52 .rdx (by decide), keep49 .rdx (by decide), keep46 .rdx (by decide), keep43 .rdx (by decide), room]
  have runs : Runs e m a s58 (scanLog e m a n) (scanData e m a (i+1) n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H58
      rw [scanLog,scanData]
      apply commit he ha _ H58 state58 out58 pr58 cu58 room58
      · rw [regs56,after];rfl
      · unfold span
        rw [← lim];exact ac
    | succ k =>
      have nz : addr (k+1) ≠ 0 := by
        have := countBound m a
        rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        exact Nat.succ_ne_zero _
      rw [ite_eq_left nz] at H58
      exact ih k (by omega) (i+1) (by omega) _ H58 state58 out58 pr58 cu58 room58 ptr ac (by rw [regs56,after])
  have rest := runs
  have run56 := prepend ha H56 (loaded ha H56) (op := i56) rfl (by change 56 + 2 ≤ 107;decide) eq56 rfl rfl rfl (items := []) rfl rest
  have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 4 ≤ 107;decide) eq52 rfl rfl rfl (items := []) rfl run56
  have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 3 ≤ 107;decide) eq49 rfl rfl rfl (items := []) rfl run52
  have run46 := prepend ha H46 (loaded ha H46) (op := i46) rfl (by change 46 + 3 ≤ 107;decide) eq46 rfl rfl rfl (items := []) rfl run49
  have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by change 43 + 3 ≤ 107;decide) eq43 rfl rfl rfl obs43 run46
  exact run43

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)


private theorem dispatch {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s43 : Cpu) (H43 : At e s43 (if count m a = 0 then 58 else 43) e.cpu.mem)
    (state43 : s43.regs.get .rdi = addr a.state) (out43 : s43.regs.get .r10 = addr a.out)
    (pr43 : s43.regs.get .r8 = addr (prevOff m a)) (cu43 : s43.regs.get .r9 = addr (curr m a))
    (room43 : s43.regs.get .rdx = addr (currOff m a - prevOff m a))
    (cn : s43.regs.get .rcx = addr (count m a)) (src : s43.regs.get .rsi = addr (curr m a))
    (zero : s43.regs.get .rax = 0) :
    Runs e m a s43 (scanLog e m a (count m a)) (scanData e m a 0 (count m a)) := by
  have z : pos m a 0 = 0 := by unfold pos;rfl
  have runs : Runs e m a s43 (scanLog e m a (count m a)) (scanData e m a 0 (count m a)) := by
    cases eq : count m a with
    | zero =>
      rw [ite_eq_left eq] at H43
      rw [scanLog,scanData]
      apply commit he ha _ H43 state43 out43 pr43 cu43 room43
      · rw [cn,eq];rfl
      · unfold span
        rw [zero,eq,z];rfl
    | succ n =>
      rw [ite_eq_right (by omega : ¬count m a = 0)] at H43
      apply scan he ha n 0 (by omega) _ H43 state43 out43 pr43 cu43 room43
      · rw [src,z,Nat.add_zero]
      · rw [zero,z];rfl
      · rw [cn,eq]
  exact runs

private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s24 : Cpu) (H24 : At e s24 24 e.cpu.mem)
    (state : s24.regs.get .rdi = addr a.state) (out : s24.regs.get .r10 = addr a.out)
    (pr : s24.regs.get .r8 = addr (prevOff m a)) (cu : s24.regs.get .r9 = addr (currOff m a))
    (nc : s24.regs.get .rcx = addr (count m a)) :
    Runs e m a s24 ((e.base+addr 24,i24) :: (e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 33,i33) :: (e.base+addr 36,zeroStatus) :: (e.base+addr 38,i38) :: (e.base+addr 41,i41) :: scanLog e m a (count m a)) (scanData e m a 0 (count m a)) := by
  have h1 := he.order
  obtain ⟨s27,eq24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  obtain ⟨H27,set24,keep24⟩ := i24Write H24 eq24
  obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  obtain ⟨H30,set27,keep27⟩ := i27Write H27 eq27
  obtain ⟨s33,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,set30,keep30⟩ := i30Write H30 eq30
  obtain ⟨s36,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,set33,keep33⟩ := i33Write H33 eq33
  obtain ⟨s38,eq36⟩ : ∃ t, t = step zeroStatus s36 := ⟨_,rfl⟩
  obtain ⟨H38,set36,keep36⟩ := i113Write H36 eq36
  obtain ⟨s41,eq38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  obtain ⟨H41,regs38,flags38⟩ := i38Write H38 eq38
  obtain ⟨s43,eq41⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  have left : s30.regs.get .rdx = addr (currOff m a - prevOff m a) := by
    rw [set27,set24,cu,keep24 _ (by decide),pr,subNat h1]
  have right : s30.regs.get .rcx = addr (count m a) := by rw [keep27 _ (by decide),keep24 _ (by decide),nc]
  have src : s33.regs.get .r9 = addr (curr m a) := by
    rw [set30,keep27 _ (by decide),keep24 _ (by decide),cu,
      keep27 _ (by decide),keep24 _ (by decide),state,BitVec.add_comm,← BitVec.ofNat_add];rfl
  have cn : s38.regs.get .rcx = addr (count m a) := by
    rw [keep36 _ (by decide),keep33 _ (by decide),keep30 _ (by decide),right]
  obtain ⟨H43,regs41⟩ := jump41 ha H41 eq41 (count m a = 0) (by
    rw [flags38]
    change Cc.eval .e (Flags.logic .q (s38.regs.get .rcx) _ _) = _
    simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q,cn]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound m a)]
    rfl)
  have state43 : s43.regs.get .rdi = addr a.state := by rw [regs41, regs38, keep36 .rdi (by decide), keep33 .rdi (by decide), keep30 .rdi (by decide), keep27 .rdi (by decide), keep24 .rdi (by decide), state]
  have out43 : s43.regs.get .r10 = addr a.out := by rw [regs41, regs38, keep36 .r10 (by decide), keep33 .r10 (by decide), keep30 .r10 (by decide), keep27 .r10 (by decide), keep24 .r10 (by decide), out]
  have pr43 : s43.regs.get .r8 = addr (prevOff m a) := by rw [regs41, regs38, keep36 .r8 (by decide), keep33 .r8 (by decide), keep30 .r8 (by decide), keep27 .r8 (by decide), keep24 .r8 (by decide), pr]
  have cu43 : s43.regs.get .r9 = addr (curr m a) := by rw [regs41, regs38, keep36 .r9 (by decide), keep33 .r9 (by decide), src]
  have room43 : s43.regs.get .rdx = addr (currOff m a - prevOff m a) := by rw [regs41, regs38, keep36 .rdx (by decide), keep33 .rdx (by decide), keep30 .rdx (by decide), left]
  have runs := dispatch he ha _ H43 state43 out43 pr43 cu43 room43
    (by rw [regs41,regs38,cn]) (by rw [regs41,regs38,keep36 _ (by decide),set33,src])
    (by rw [regs41,regs38,set36])
  have rest := runs
  have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by change 41 + 2 ≤ 107;decide) eq41 rfl rfl rfl (items := []) rfl rest
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 3 ≤ 107;decide) eq38 rfl rfl rfl (items := []) rfl run41
  have run36 := prepend ha H36 (loaded ha H36) (op := zeroStatus) rfl (by change 36 + 2 ≤ 107;decide) eq36 rfl rfl rfl (items := []) rfl run38
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by change 33 + 3 ≤ 107;decide) eq33 rfl rfl rfl (items := []) rfl run36
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 107;decide) eq30 rfl rfl rfl (items := []) rfl run33
  have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 3 ≤ 107;decide) eq27 rfl rfl rfl (items := []) rfl run30
  have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 3 ≤ 107;decide) eq24 rfl rfl rfl (items := []) rfl run27
  simp only [List.nil_append] at run24
  exact run24
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList,EpochReset.argsList])
  have out : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList,EpochReset.argsList])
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
  have load17 : s17.mem.readSize .q (s17.regs.get .rdi + addr (head a.preset+24)) = addr (count m a) := by
    rw [loc17,H17.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Inside a (a.state+head a.preset+24) 8).fits he)
  have obs17 : accessOf (i17 a.preset) s17 = [⟨false,addr (a.state+head a.preset+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset] <;> simpa [addr] using loc17
  have pr : s24.regs.get .r8 = addr (prevOff m a) := by
    rw [keep17 _ (by decide),keep10 _ (by decide),set3,load3]
  have cu : s24.regs.get .r9 = addr (currOff m a) := by rw [keep17 _ (by decide),set10,load10]
  have nc : s24.regs.get .rcx = addr (count m a) := by rw [set17,load17]
  have arg : s24.regs.get .rdi = addr a.state := by rw [keep17 .rdi (by decide), keep10 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), state]
  have dst : s24.regs.get .r10 = addr a.out := by rw [keep17 .r10 (by decide), keep10 .r10 (by decide), keep3 .r10 (by decide), set0,out]
  have rest := prepare he ha s24 H24 arg dst pr cu nc
  have run17 := prepend ha H17 (loaded ha H17) (op := (i17 a.preset)) rfl (by change 17 + 7 ≤ 107;decide) eq17 rfl rfl rfl obs17 rest
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.preset)) rfl (by change 10 + 7 ≤ 107;decide) eq10 rfl rfl rfl obs10 run17
  have run3 := prepend ha H3 (loaded ha H3) (op := (i3 a.preset)) rfl (by change 3 + 7 ≤ 107;decide) eq3 rfl rfl rfl obs3 run10
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 107;decide) eq0 rfl rfl rfl (items := []) rfl run3
  simp only [List.cons_append,List.nil_append] at run0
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
  have loop (hit : Bounds m a) (k n : Nat) (lim : k+n = span m a) :
      Good e a (loopData e m a k n) := by
    induction n generalizing k with
    | zero =>
      intro x hx
      rw [loopData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;right;right;exact ⟨_,.inl rfl,rfl⟩
      exact ret x hx
    | succ n ih =>
      intro x hx
      rw [loopData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;left
        exact ⟨_,inside (currInside hit (by unfold blocks8;omega)),rfl⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · right;left
        exact ⟨_,.inr (inside (prevInside hit (by unfold blocks8;omega))),rfl⟩
      exact ih (k+1) (by omega) x hx
  have scan (k n : Nat) (lim : k+n = count m a) : Good e a (scanData e m a k n) := by
    induction n generalizing k with
    | zero =>
      intro x hx
      rw [scanData,roomData] at hx
      split at hx
      · exact ret x hx
      · next cu =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl|rfl|rfl|hx
        · right;right;right;left;exact ⟨_,fixedInside he (by unfold currCount;omega),rfl⟩
        · right;right;right;right;exact ⟨_,.inr (fixedInside he (by unfold prevCount;omega)),rfl⟩
        · right;right;right;right;exact ⟨_,.inr (fixedInside he (by unfold currCount;omega)),rfl⟩
        exact loop (bounds he (by unfold sufficient;omega)) 0 _ (Nat.zero_add _) _ hx
    | succ n ih =>
      intro x hx
      rw [scanData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;right;left;exact ⟨_,posInside he (i := k) (by omega),rfl⟩
      exact ih (k+1) (by omega) _ hx
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
  · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
  · right;right;right;left;exact ⟨_,fixedInside he (by omega),rfl⟩
  exact scan 0 _ (Nat.zero_add _) x hx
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
  have len (n : Nat) : (loopLog e n).length = n+4 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [loopLog,List.length_cons,ih]
  have scanLen (n : Nat) : (scanLog e m a n).length = 5*n + (roomLog e m a).length := by
    induction n with
    | zero => simp [scanLog]
    | succ n ih => simp only [scanLog,List.length_cons,ih];omega
  constructor
  · by_cases b : currOff m a - prevOff m a < span m a <;>
      simp only [trace,scanLen,b,ite_true,ite_false,roomLog,missLog,copyLog,len,List.length_cons,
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
  obtain ⟨p,c,n,r,u⟩ := sameHeader he (fun q h => hm q h (fun x => x))
  have data (k i : Nat) : loopData e₁ m₁ a k i = loopData e₂ m₂ a k i := by
    induction i generalizing k with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopData,ih,prev,curr,c,p]
  have loop (i : Nat) : loopLog e₁ i = loopLog e₂ i := by
    induction i with
    | zero => simp only [loopLog,hp.1]
    | succ i ih => simp only [loopLog,ih,hp.1]
  have sd (i k : Nat) (lim : k+i = count m₁ a) : scanData e₁ m₁ a k i = scanData e₂ m₂ a k i := by
    induction i generalizing k with
    | zero => simp only [scanData,roomData,data,p,c,r,returnData,hp.2.2.2.2.2.1] <;> rfl
    | succ i ih =>
      have eq := ih (k+1) (by omega)
      simp only [scanData,eq,curr,c,u k (by omega)]
  have sl (i : Nat) : scanLog e₁ m₁ a i = scanLog e₂ m₂ a i := by
    induction i with
    | zero => simp only [scanLog,roomLog,missLog,copyLog,loop,p,c,r,hp.1] <;> rfl
    | succ i ih => simp only [scanLog,ih,hp.1]
  have eq := sd (count m₁ a) 0 (by omega)
  rw [n] at eq
  simp only [trace,accesses,sl,n,eq,hp.1] <;> constructor <;> first | rfl | trivial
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

abbrev ControlTrace : Prop := Lantern.Reference.ParticipationRecordUpdates.ControlTrace machine controlExecution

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
      | (intro i hi; rw [show count mem.read args = 0 by decide +kernel] at hi;omega)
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

end Lantern.Proofs.X86_64.lantern_process_participation_record_updates

namespace Lantern.X86_64.lantern_process_participation_record_updates

abbrev machine := Lantern.Proofs.X86_64.lantern_process_participation_record_updates.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_process_participation_record_updates.stepBound

theorem equal : Lantern.Reference.ParticipationRecordUpdates.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_process_participation_record_updates.equal

theorem publicTrace : Lantern.Reference.ParticipationRecordUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_process_participation_record_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ParticipationRecordUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_process_participation_record_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_process_participation_record_updates.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_process_participation_record_updates.controlTrace

end Lantern.X86_64.lantern_process_participation_record_updates
