import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.UpdatePayloadExpectedWithdrawals
import LanternModels.X86_64.lantern_update_payload_expected_withdrawalsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpdatePayloadExpectedWithdrawals Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_update_payload_expected_withdrawals.bytes0
  | .minimal => lantern_update_payload_expected_withdrawals.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 13+span _m a

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩
private def i4 (p : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (head p)}), 7⟩
private def i11 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
private def i14 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
private def i17 : Instr := ⟨.imulr .q .rcx (.reg .r9) (some (addr 48)), 4⟩
private def i21 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
private def i24 : Instr := ⟨.jcc .b 19, 2⟩
private def i26 (p : Preset) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (head p+8)}) (.reg .r9), 7⟩
private def i33 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩
private def i36 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩
private abbrev i40 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private def i45 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x4e, 0x10]),
   (4, (i4 p), if p = .mainnet then [0x4c, 0x8b, 0x87, 0x30, 0xd7, 0x29, 0x00] else [0x4c, 0x8b, 0x87, 0x38, 0x2d, 0x00, 0x00]),
   (11, i11, [0x48, 0x8b, 0x17]),
   (14, i14, [0x4c, 0x29, 0xc2]),
   (17, i17, [0x49, 0x6b, 0xc9, 0x30]),
   (21, i21, [0x48, 0x39, 0xca]),
   (24, i24, [0x72, 0x13]),
   (26, (i26 p), if p = .mainnet then [0x4c, 0x89, 0x8f, 0x38, 0xd7, 0x29, 0x00] else [0x4c, 0x89, 0x8f, 0x40, 0x2d, 0x00, 0x00]),
   (33, i33, [0x4c, 0x01, 0xc7]),
   (36, i36, [0x48, 0x83, 0xc6, 0x18]),
   (40, i40, [0xf3, 0xa4]),
   (42, zeroStatus, [0x31, 0xc0]),
   (44, returnInstr, [0xc3]),
   (45, i45, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (50, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 51 := by cases p <;> decide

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
    (fits : i + op.len ≤ 51) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 51)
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
    X86.step i0 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i4Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i4 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (head p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i4Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i4 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (head p))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i4Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i11Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r8) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .r8) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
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
private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .r9 * addr 48 ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i17,step_imulr .q .rcx _ (some (addr 48)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .r8) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .r8) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) 24 s.flags)).setReg .q .rsi (s.regs.get .rsi + 24)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + 24) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i45Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i45Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i21Step {s : Cpu} (h : s.ms = none) :
    X86.step i21 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i21Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i21 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i21Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump24 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 24 e.cpu.mem) (ht : t = step i24 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 45 else 26) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 26 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (19) = e.base + addr 45 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (19)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨45,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 45 else e.base+addr 26} := by
    rw [ht,i24,step_jcc .b _ h.live (fun _ => canon)]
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
private theorem step_i40_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i40 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i40_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i40 s = { s with rip := s.rip + 2#64 } := by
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

private theorem i26Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i26 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+8)) (s.regs.get .r9)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def loopLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 40,i40),(e.base+addr 42,zeroStatus),(e.base+addr 44,returnInstr)]
  | n+1 => (e.base+addr 40,i40)::loopLog e n

def loopData (e : Env) (m : Memory) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨false,addr (curr a+k),1⟩ :: ⟨true,addr (prev m a+k),1⟩ :: loopData e m a (k+1) n

private theorem preserveImage {e : Env} {m : Memory} {a : Args} {x : Nat} (ha : admitted e m a)
    (he : Entry m a) {b : Mem} (hload : bytesLoaded (imageBytes a.preset) e.base b)
    (h : Mutable a x 1) (v : Val) :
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
    (s : Cpu) (h : At e s 40 s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrdi : s.regs.get .rdi = addr (prev m a+k))
    (hrsi : s.regs.get .rsi = addr (curr a+k))
    (hload : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (pref : Prefix m a k s.mem.read) :
    Runs e m a s (loopLog e rem) (loopData e m a k rem) := by
  have lim := bounds he hit
  have hn_lt := spanBound he
  induction rem generalizing k s with
  | zero =>
    have hk : k = span m a := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i40 s = [] := by simp [accessOf,dataAccesses,hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i40 s := (step_i40_done s h.live hz).symm
    have H : At e t 42 s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
    obtain ⟨u,eq42⟩ : ∃ b, b = step zeroStatus t := ⟨_,rfl⟩
    obtain ⟨U,set42,keep42⟩ := i113Write H eq42
    have tail := done he ha 44 rfl (by decide) u U hload (by
      rw [set42];exact pref.finish he hit hk)
    have ret := prepend ha H hload (op := zeroStatus) rfl (by decide) eq42 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h hload (op := i40) rfl (by decide) ht rfl rfl rfl data ret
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
    have hstep := step_i40_iter s hms hnz hdf
    let s1 := X86.step i40 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr 40 := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rsi : s1.regs.get .rsi = addr (curr a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdi .rsi (by decide),
        regs_set_same, hrsi]
      change BitVec.ofNat 64 (curr a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (curr a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rdi : s1.regs.get .rdi = addr (prev m a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (prev m a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (prev m a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have inside : Mutable a (prev m a+k) 1 := prevInside lim (by unfold blocks8;omega)
    have src : s.mem.read (addr (curr a+k)) = m (addr (curr a+k)) := by
      rcases lim with ⟨_,_,_,_,_,sep⟩
      unfold Apart at sep
      have : a.list ≤ curr a := Nat.le_add_right ..
      have b : curr a+k < 2^64 := by unfold blocks8 at *;omega
      apply pref.frame <;> simp only [Within,prevCount,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt b] <;> unfold blocks8 at * <;> omega
    have hread_src : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (curr a + k))).zeroExtend 64 := by
      rw [hrsi]
      simp only [Mem.readSize, Size.bytes, Mem.readN]
      rw [src]
      simp [BitVec.zeroExtend]
    have hs1_mem_eq : s1.mem = s.mem.writeSize .b (addr (prev m a + k)) ((m (addr (curr a + k))).zeroExtend 64) := by
      dsimp [s1]; rw [hstep, hrdi, hread_src]
    have hs1 : At e s1 40 s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc hx h11
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hsi.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc hx h11
      · dsimp [s1];rw [hstep];exact h.fp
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
      (by rw [hs1_mem_eq];exact preserveImage ha he hload inside _) next
    have data : accessOf i40 s =
        ([⟨false,addr (curr a+k),1⟩,⟨true,addr (prev m a+k),1⟩] : List DataAccess) := by
      simp [accessOf,dataAccesses,hrsi,hrdi,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i40) rfl (by decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail

def missLog (e : Env) : Log := [(e.base+addr 45,i45),(e.base+addr 50,returnInstr)]

def copyLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 26,(i26 a.preset)) :: (e.base+addr 33,i33) :: (e.base+addr 36,i36) :: loopLog e (span m a)

def roomLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 21,i21) :: (e.base+addr 24,i24) :: if capacityAt m a - prevOff m a < span m a then missLog e else copyLog e m a

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 4,(i4 a.preset)) :: (e.base+addr 11,i11) :: (e.base+addr 14,i14) :: (e.base+addr 17,i17) :: roomLog e m a

def roomData (e : Env) (m : Memory) (a : Args) :=
  if capacityAt m a - prevOff m a < span m a then returnData e else
    ⟨true,addr (prevCount a),8⟩ :: loopData e m a 0 (span m a)

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.list+16),8⟩ :: ⟨false,addr (a.state+head a.preset),8⟩ ::
    ⟨false,addr a.state,8⟩ :: roomData e m a

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s45 : Cpu) (H45 : At e s45 45 e.cpu.mem) (miss : ¬sufficient m a) :
    Runs e m a s45 (missLog e) (returnData e) := by
  obtain ⟨s50,eq45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H50,set45,keep45⟩ := i45Write H45 eq45
  have ok : Post m a (s50.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set45,show e.cpu.mem.read = m from funext ha.2.memory];exact postError miss
  have rest := done he ha 50 rfl (by decide) s50 H50 (H50.memory ▸ loaded ha H50) ok
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by change 45 + 5 ≤ 51;decide) eq45 rfl rfl rfl (items := []) rfl rest
  exact run45

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient m a) (s26 : Cpu) (H26 : At e s26 26 e.cpu.mem)
    (state : s26.regs.get .rdi = addr a.state) (src : s26.regs.get .rsi = addr a.list)
    (pr : s26.regs.get .r8 = addr (prevOff m a)) (nc : s26.regs.get .r9 = addr (count m a))
    (nv : s26.regs.get .rcx = addr (span m a)) :
    Runs e m a s26 (copyLog e m a)
      (⟨true,addr (prevCount a),8⟩ :: loopData e m a 0 (span m a)) := by
  have img26 := loaded ha H26
  obtain ⟨s33,eq26⟩ : ∃ t, t = step (i26 a.preset) s26 := ⟨_,rfl⟩
  have loc26 : s26.regs.get .rdi + addr (head a.preset+8) = addr (prevCount a) := by
    rw [state,← BitVec.ofNat_add];unfold prevCount;rw [Nat.add_assoc]
  have obs26 : accessOf (i26 a.preset) s26 = [⟨true,addr (prevCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset] <;> simpa [addr] using loc26
  have val26 : s26.regs.get .r9 = addr (count m a) := by rw [nc] <;> rfl
  have inside26 : Mutable a (prevCount a) 8 := fixedInside he (by unfold prevCount;omega)
  have regs26 : s33.regs = s26.regs := by rw [eq26,i26Step _ H26.live];rfl
  have H33 : At e s33 33 s33.mem := by
    rw [eq26,i26Step _ H26.live]
    exact ⟨H26.live,by rw [Cpu.setRip_rip,H26.pc,BitVec.add_assoc];rfl,rfl,H26.regs,H26.direction,H26.fp⟩
  have mem26 : s33.mem = s26.mem.writeSize .q (addr (prevCount a)) (addr (count m a)) := by
    rw [eq26,i26Step _ H26.live,loc26,val26];rfl
  obtain ⟨img33,w26⟩ := write ha img26 (prevCount a) (count m a) (inside26.fits he)
    (UpdatePayloadExpectedWithdrawals.u64At_lt ..) inside26.wr
  rw [← mem26] at img33 w26
  obtain ⟨s36,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,set33,keep33⟩ := i33Write H33 eq33
  obtain ⟨s40,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H40,set36,keep36⟩ := i36Write H36 eq36
  rw [H26.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w26
  have pref := start w26
  have dst : s40.regs.get .rdi = addr (prev m a) := by
    rw [keep36 _ (by decide),set33,regs26,state,pr,← BitVec.ofNat_add];rfl
  have tail := copyLoop he ha hit (span m a) 0 rfl s40 (by rw [H40.memory];exact H40)
    (by rw [keep36 _ (by decide),keep33 _ (by decide),regs26,nv])
    dst (by rw [set36,keep33 _ (by decide),regs26,src,Nat.add_zero];simp only [curr,addr,BitVec.ofNat_add];rfl)
    (by rw [H40.memory];exact img33) (by rw [H40.memory];exact pref)
  have run36 := prepend ha H36 (H36.memory.symm ▸ img33) (op := i36) rfl (by change 36+4 ≤ 51;decide) eq36 rfl rfl rfl (items := []) rfl tail
  have run33 := prepend ha H33 img33 (op := i33) rfl (by change 33+3 ≤ 51;decide) eq33 rfl rfl rfl (items := []) rfl run36
  have run26 := prepend ha H26 img26 (op := (i26 a.preset)) rfl (by change 26+7 ≤ 51;decide) eq26 rfl rfl rfl obs26 run33
  exact run26

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s21 : Cpu) (H21 : At e s21 21 e.cpu.mem)
    (state : s21.regs.get .rdi = addr a.state)
    (src : s21.regs.get .rsi = addr a.list)
    (pr : s21.regs.get .r8 = addr (prevOff m a))
    (nc : s21.regs.get .r9 = addr (count m a))
    (room : s21.regs.get .rdx = addr (capacityAt m a - prevOff m a))
    (nv : s21.regs.get .rcx = addr (span m a)) :
    Runs e m a s21 (roomLog e m a) (roomData e m a) := by
  unfold roomLog roomData
  obtain ⟨s24,eq21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  obtain ⟨H24,regs21,flags21⟩ := i21Write H21 eq21
  obtain ⟨s26,eq24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have ub : capacityAt m a - prevOff m a < 2^64 := by
    have : capacityAt m a < 2^64 := UpdatePayloadExpectedWithdrawals.u64At_lt ..
    omega
  obtain ⟨H26,regs24⟩ := jump24 ha H24 eq24 (capacityAt m a - prevOff m a < span m a) (by
    rw [flags21]
    change Cc.eval .b (Flags.sub .q _ _ _) = _
    rw [ccBelow,room,nv]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ub,
      Nat.mod_eq_of_lt (show span m a < 2^64 by have := spanBound he;omega)])
  by_cases bad : capacityAt m a - prevOff m a < span m a
  · rw [ite_eq_left bad] at H26
    simp only [ite_eq_left bad]
    have rest := miss he ha s26 H26 (by unfold sufficient;omega)
    have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 2 ≤ 51;decide) eq24 rfl rfl rfl (items := []) rfl rest
    have run21 := prepend ha H21 (loaded ha H21) (op := i21) rfl (by change 21 + 3 ≤ 51;decide) eq21 rfl rfl rfl (items := []) rfl run24
    exact run21
  rw [ite_eq_right bad] at H26
  simp only [ite_eq_right bad]
  have runs : Runs e m a s26 (copyLog e m a)
      (⟨true,addr (prevCount a),8⟩ :: loopData e m a 0 (span m a)) := by
    apply copy he ha (by unfold sufficient;omega) _ H26 <;> rw [regs24,regs21] <;> assumption
  have rest := runs
  have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 2 ≤ 51;decide) eq24 rfl rfl rfl (items := []) rfl rest
  have run21 := prepend ha H21 (loaded ha H21) (op := i21) rfl (by change 21 + 3 ≤ 51;decide) eq21 rfl rfl rfl (items := []) rfl run24
  exact run21

private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have src : s0.regs.get .rsi = addr a.list := ha.2.argValues 1 (by simp [argsList])
  unfold trace accesses
  obtain ⟨s4,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  have nc : s4.regs.get .r9 = addr (count m a) := by
    rw [set0,src,← BitVec.ofNat_add,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((countInside he).fits he)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.list+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,src,addr,BitVec.ofNat_add] <;> rfl
  obtain ⟨s11,eq4⟩ : ∃ t, t = step (i4 a.preset) s4 := ⟨_,rfl⟩
  obtain ⟨H11,set4,keep4⟩ := i4Write a.preset H4 eq4
  have ptr4 : s4.regs.get .rdi = addr a.state := by rw [keep0 _ (by decide),state]
  have pr : s11.regs.get .r8 = addr (prevOff m a) := by
    rw [set4,ptr4,← BitVec.ofNat_add,H4.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Mutable a (a.state+head a.preset) 8).fits he)
  have obs4 : accessOf (i4 a.preset) s4 = [⟨false,addr (a.state+head a.preset),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i4,Ea.addr,Ea.offset,ptr4,addr,BitVec.ofNat_add]
  obtain ⟨s14,eq11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,set11,keep11⟩ := i11Write H11 eq11
  have ptr11 : s11.regs.get .rdi = addr a.state := by rw [keep4 _ (by decide),ptr4]
  have cap : s14.regs.get .rdx = addr (capacityAt m a) := by
    rw [set11,ptr11,H11.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ((fixedInside he (by omega) : Mutable a a.state 8).fits he)
  have obs11 : accessOf i11 s11 = [⟨false,addr a.state,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset,ptr11]
  obtain ⟨s17,eq14⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H17,set14,keep14⟩ := i14Write H14 eq14
  obtain ⟨s21,eq17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H21,set17,keep17⟩ := i17Write H17 eq17
  have room : s21.regs.get .rdx = addr (capacityAt m a - prevOff m a) := by
    rw [keep17 _ (by decide),set14,cap,keep11 _ (by decide),pr,subNat he.order]
  have nv : s21.regs.get .rcx = addr (span m a) := by
    rw [set17,keep14 _ (by decide),keep11 _ (by decide),keep4 _ (by decide),nc,← BitVec.ofNat_mul]
    unfold span
    rw [Nat.mul_comm]
  have tail := commit he ha _ H21
    (by rw [keep17 .rdi (by decide), keep14 .rdi (by decide), keep11 .rdi (by decide), ptr11]) (by rw [keep17 .rsi (by decide), keep14 .rsi (by decide), keep11 .rsi (by decide), keep4 .rsi (by decide), keep0 .rsi (by decide), src])
    (by rw [keep17 .r8 (by decide), keep14 .r8 (by decide), keep11 .r8 (by decide), pr]) (by rw [keep17 .r9 (by decide), keep14 .r9 (by decide), keep11 .r9 (by decide), keep4 .r9 (by decide), nc]) room nv
  have rest := tail
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 4 ≤ 51;decide) eq17 rfl rfl rfl (items := []) rfl rest
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by change 14 + 3 ≤ 51;decide) eq14 rfl rfl rfl (items := []) rfl run17
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 3 ≤ 51;decide) eq11 rfl rfl rfl obs11 run14
  have run4 := prepend ha H4 (loaded ha H4) (op := (i4 a.preset)) rfl (by change 4 + 7 ≤ 51;decide) eq4 rfl rfl rfl obs4 run11
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 4 ≤ 51;decide) eq0 rfl rfl rfl obs0 run4
  exact run0

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    (∃ q, Writable a q ∧ x = ⟨true,q,1⟩) ∨ (∃ q, Readable a q ∧ x = ⟨false,q,1⟩) ∨
    (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩) ∨
    (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩)

private def Good (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) := by
  have ret : Good e a (returnData e) := fun _ h => Or.inl (List.mem_singleton.mp h)
  have inside {x : Nat} (h : Inside a x 1) : Readable a (addr x) := by
    simpa only [BitVec.add_zero,show addr 0 = 0#64 from rfl] using h.atByte he (by decide : 0 < 1)
  have dst {x : Nat} (h : Mutable a x 1) : Writable a (addr x) := by
    simpa only [BitVec.add_zero,show addr 0 = 0#64 from rfl] using h.atByte he (by decide : 0 < 1)
  have loop (hit : Bounds m a) (k n : Nat) (lim : k+n = span m a) :
      Good e a (loopData e m a k n) := by
    induction n generalizing k with
    | zero => exact ret
    | succ n ih =>
      intro x hx
      rw [loopData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;left
        exact ⟨_,inside (currInside hit (by unfold blocks8;omega)),rfl⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · right;left
        exact ⟨_,dst (prevInside hit (by unfold blocks8;omega)),rfl⟩
      exact ih (k+1) (by omega) x hx
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · right;right;right;left;exact ⟨_,countInside he,rfl⟩
  · right;right;right;left;exact ⟨_,(fixedInside he (by omega)).inside,rfl⟩
  · right;right;right;left;exact ⟨_,(fixedInside he (by omega)).inside,rfl⟩
  unfold roomData at hx
  split at hx
  · exact ret x hx
  · rcases List.mem_cons.mp hx with rfl|hx
    · right;right;right;right;exact ⟨_,fixedInside he (by unfold prevCount;omega),rfl⟩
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
    exact fit.atByte he (List.mem_range.mp hj)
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
  · by_cases b : capacityAt m a - prevOff m a < span m a <;>
      simp only [trace,b,ite_true,ite_false,roomLog,missLog,copyLog,len,List.length_cons,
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
  obtain ⟨p,c,_,r⟩ := sameHeader he (fun q h => hm q h (fun x => x))
  have data (k i : Nat) : loopData e₁ m₁ a k i = loopData e₂ m₂ a k i := by
    induction i generalizing k with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopData,ih,prev,curr,c,p]
  have loop (i : Nat) : loopLog e₁ i = loopLog e₂ i := by
    induction i with
    | zero => simp only [loopLog,hp.1]
    | succ i ih => simp only [loopLog,ih,hp.1]
  simp only [trace,accesses,roomLog,copyLog,missLog,loop,roomData,data,p,c,r,returnData,
    hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial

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

abbrev ControlTrace : Prop := Lantern.Reference.UpdatePayloadExpectedWithdrawals.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,0x20038,0x30000,0x8000,24⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20039 128).write 0x22d71 64
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.list)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (unfold span;decide +kernel)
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0x8000 p ∨ Within 0x30000 24 p)
        unfold Within
        omega
      · change ¬(Within 0x20038 0x8000 p); unfold Within; omega
    · intro p hp
      change (Within 0x20038 0x8000 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals

namespace Lantern.X86_64.lantern_update_payload_expected_withdrawals

abbrev machine := Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.stepBound

theorem equal : Lantern.Reference.UpdatePayloadExpectedWithdrawals.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.equal

theorem publicTrace : Lantern.Reference.UpdatePayloadExpectedWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.UpdatePayloadExpectedWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_update_payload_expected_withdrawals.controlTrace

end Lantern.X86_64.lantern_update_payload_expected_withdrawals
