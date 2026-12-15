import LanternReference.ProcessEth1DataReset
import LanternModels.X86_64.lantern_process_eth1_data_resetImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProcessEth1DataReset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProcessEth1DataReset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.EpochReset (Entry argsList Write slot)
open Lantern.Reference.ComputeEpochAtSlot (log2SlotsPerEpoch)

private abbrev kind := EpochReset.Kind.votes
private abbrev dest := EpochReset.destination kind
private abbrev reset := EpochReset.reset kind
private abbrev Writable := EpochReset.Writable kind
private abbrev Post := EpochReset.Post kind
private abbrev Interim := EpochReset.Interim kind

def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_process_eth1_data_reset.bytes0
  | .minimal => lantern_process_eth1_data_reset.bytes1

abbrev stepBound (_m : Memory) (_a : Args) : Nat := 9

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec
private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 48 }), 4⟩
private def i1 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i2 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def i3 (p : Preset) : Instr := ⟨.bin .and .q (.reg .rax) (.imm (addr ((EpochReset.period kind p).toNat - 1))), 4⟩
private def i4 : Instr := ⟨.jcc .ne 11, 2⟩
private def i5 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := addr (EpochReset.offset kind p) }) (.imm 0), 11⟩
private def i6 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x47, 0x30]),
   (4, (i1 p), (if p = .mainnet then [0x48, 0xc1, 0xe8, 0x5] else [0x48, 0xc1, 0xe8, 0x3])),
   (8, i2, [0x48, 0x83, 0xc0, 0x1]),
   (12, (i3 p), (if p = .mainnet then [0x48, 0x83, 0xe0, 0x3f] else [0x48, 0x83, 0xe0, 0x3])),
   (16, i4, [0x75, 0xb]),
   (18, (i5 p), (if p = .mainnet then [0x48, 0xc7, 0x87, 0x18, 0x1, 0x8, 0x0, 0x0, 0x0, 0x0, 0x0] else [0x48, 0xc7, 0x87, 0x18, 0x11, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0])),
   (29, i6, [0x48, 0xc7, 0x1, 0x0, 0x0, 0x0, 0x0]),
   (36, zeroStatus, [0x31, 0xc0]),
   (38, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 39 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs => (regs g hg hc hd he8 h10 hs).trans (h.regs g hg hc hd he8 h10 hs),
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
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have z := bodySize p; first | omega | split at z <;> omega)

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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.preset) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable m a q) :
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
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have z := bodySize a.preset; first | omega | split at z <;> omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 39) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 39)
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
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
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

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rax ((s.mem.readSize .q (s.regs.get .rdi + addr 48)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = ((s.mem.readSize .q (s.regs.get .rdi + addr 48))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i1Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i1 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax >>> log2SlotsPerEpoch p := by
  intro b
  unfold b i1
  rw [step_shift_reg_nonzero .shr .q .rax _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]

private theorem i2Step {s : Cpu} (h : s.ms = none) :
    X86.step i2 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) 1 s.flags)).setReg .q .rax (s.regs.get .rax + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i2Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i2 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i2Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem i3Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .rax &&& addr ((EpochReset.period kind p).toNat - 1)
    X86.step (i3 p) s =
      ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip
        (s.rip + addr 4) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,trunc_q,v]
  <;> rfl

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump16 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 16 e.cpu.mem) (ht : t = step i4 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 29 else 18) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 18 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (11) = e.base + addr 29 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (11)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨29,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 29 else e.base+addr 18} := by
    rw [ht,i4,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem putState {s : Cpu} (p : Preset) (h : s.ms = none) :
    X86.step (i5 p) s =
      (s.writeMem .q (s.regs.get .rdi + addr (EpochReset.offset kind p)) 0).setRip (s.rip + 11) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


private theorem putResult {s : Cpu} (h : s.ms = none) :
    X86.step i6 s = (s.writeMem .q (s.regs.get .rcx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


private def lastLog (e : Env) (_a : Args) : Log :=
  [(e.base+addr 29,i6),(e.base+addr 36,zeroStatus),(e.base+addr 38,returnInstr)]

private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem publish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} {old : Mem} (B : At e b 29 old)
    (bytes : bytesLoaded (imageBytes a.preset) e.base old) (hw : Interim m a old.read) :
    Runs e m a b (lastLog e a) (exitData e a) := by
  obtain ⟨d,hd⟩ : ∃ d, d = step i6 b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus d := ⟨_,rfl⟩
  have out : b.regs.get .rcx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  have D : At e d 36 (old.writeSize .q (addr a.out) 0) := by
    rw [hd,putResult B.live,out]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];cases a.preset <;> rfl,
      by change b.mem.writeSize _ _ _ = _; rw [B.memory],B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha bytes a.out 0 he.outFits (by decide) (fun _ h => Or.inl h)
  obtain ⟨F,v,_⟩ := i66Write D hf
  have F' : At e f 38 (old.writeSize .q (addr a.out) 0) := by
    rw [show 38 = 36 + 2 from by cases a.preset <;> rfl]
    exact F
  have last := done he ha 38 rfl (by decide) f F' img (by
    rw [v]; exact EpochReset.after he hw w)
  have clear := prepend ha D (D.memory.symm ▸ img) (op := zeroStatus) rfl (by decide) hf rfl rfl rfl (items := []) rfl last
  have acc : accessOf i6 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i6,Ea.addr,Ea.offset,out]
  exact prepend ha B (B.memory.symm ▸ bytes) (op := i6) rfl (by decide) hd rfl rfl rfl acc clear

private def clearLog (e : Env) (a : Args) : Log := (e.base+addr 18,(i5 a.preset)) :: lastLog e a
private def clearData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨true,addr (dest m a),8⟩ :: exitData e a

private theorem clear {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} (B : At e b 18 e.cpu.mem)
    (yes : reset m a) :
    Runs e m a b (clearLog e a) (clearData e m a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step (i5 a.preset) b := ⟨_,rfl⟩
  have state : b.regs.get .rdi = addr a.state :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have loc : b.regs.get .rdi + addr (EpochReset.offset kind a.preset) = addr (dest m a) := by
    rw [state]
    simp only [← BitVec.ofNat_add,dest,EpochReset.destination,EpochReset.delta,kind,ref,
      reduceCtorEq,ite_true,ite_false,Nat.add_zero]

  let first := e.cpu.mem.writeSize .q (addr (dest m a)) 0
  have C : At e c 29 first := by
    rw [hc,putState _ B.live,loc]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];cases a.preset <;> rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory],B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) (dest m a) 0
    (EpochReset.fits he kind) (by decide) (fun _ h => Or.inr ⟨yes,h⟩)
  rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
  have tail := publish he ha C img ⟨fun _ => w,fun h => (h yes).elim⟩
  have data : accessOf (i5 a.preset) b = [⟨true,addr (dest m a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i5,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using loc
  exact prepend ha B (loaded ha B) (op := i5 a.preset) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) hc rfl rfl rfl data tail


def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 4,(i1 a.preset)) :: (e.base+addr 8,i2) :: (e.base+addr 12,(i3 a.preset)) :: (e.base+addr 16,i4) ::
    (if reset m a then clearLog e a else lastLog e a)

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: (if reset m a then clearData e m a else exitData e a)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  obtain ⟨s7,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write H0 eq0
  have arg0 : s0.regs.get .rdi = addr a.state := by
    exact ha.2.argValues 0 (by simp [argsList])
  have loc0 : s0.regs.get .rdi + addr 48 = addr (a.state+48) := by
    rw [arg0,← BitVec.ofNat_add]
  have load0 : s0.mem.readSize .q (s0.regs.get .rdi + addr 48) = addr (u64At m (a.state+48)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.state+48) 8 by
      have hf := he.stateFit;have := (EpochReset.layout he kind).1;unfold Fits at hf ⊢;omega)
  have access0 : accessOf i0 s0 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,arg0]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s8,h1⟩ : ∃ b, b = step (i1 a.preset) s7 := ⟨_,rfl⟩
  obtain ⟨l1,p1,m1,g1,d1,f1,r1⟩ := i1Step a.preset H7.live
  have H8 : At e s8 8 e.cpu.mem := by
    rw [h1]
    exact H7.same (len := 4) l1 p1 m1 (fun u hr _ _ _ _ _ => g1 u hr) d1 f1
  obtain ⟨s12,h2⟩ : ∃ b, b = step i2 s8 := ⟨_,rfl⟩
  obtain ⟨H12,r2,_⟩ := i2Write H8 h2
  obtain ⟨b,h3⟩ : ∃ b, b = step (i3 a.preset) s12 := ⟨_,rfl⟩
  have index : s12.regs.get .rax &&& addr ((EpochReset.period kind a.preset).toNat-1) = addr (ref m a) := by
    rw [r2,h1,r1,set0,load0]
    exact EpochReset.mask kind m a
  have B : At e b 16 e.cpu.mem := by
    rw [h3,i3Step _ H12.live,show 16 = 12 + 4 from by cases a.preset <;> rfl]
    refine H12.same (len := 4) H12.live rfl rfl ?_ rfl rfl
    intro g hrax _ _ _ _ _
    cases g <;> first | rfl | exact (hrax rfl).elim

  have flag : Cc.eval .ne b.flags = decide (¬reset m a) := by
    have h := EpochReset.validIndex kind m a
    have lt : (EpochReset.period kind a.preset).toNat < 2^64 := by cases a.preset <;> decide
    have eq : addr (ref m a) = 0#64 ↔ reset m a := by
      simp only [reset,EpochReset.reset,kind,reduceCtorEq,false_or,ref]
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans h lt)]
      rfl
    rw [h3,i3Step _ H12.live]
    simp only [Cpu.setRip,Cpu.setFlags,Cpu.setReg,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,
      trunc_q,index]
    apply Bool.eq_iff_iff.mpr
    simp [eq]
  obtain ⟨c,h4⟩ : ∃ c, c = step i4 b := ⟨_,rfl⟩
  obtain ⟨C,_⟩ := jump16 ha B h4 _ flag
  have tail : Runs e m a c (if reset m a then clearLog e a else lastLog e a)
      (if reset m a then clearData e m a else exitData e a) := by
    by_cases yes : reset m a
    · rw [ite_eq_right (fun no => no yes)] at C
      rw [ite_eq_left yes,ite_eq_left yes]; exact clear he ha C yes
    · rw [ite_eq_left yes] at C
      rw [ite_eq_right yes,ite_eq_right yes]
      exact publish he ha C (ha.1.loaded ▸ ha.2.loaded)
        ⟨fun h => (yes h).elim,fun _ => funext ha.2.memory⟩
  rw [trace,accesses]
  have tail := prepend ha B (loaded ha B) (op := i4)
    rfl (by decide) h4 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha H12 (loaded ha H12) (op := (i3 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h3 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha H8 (loaded ha H8) (op := i2)
    rfl (by decide) h2 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha H7 (loaded ha H7) (op := (i1 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h1 rfl rfl rfl (items := []) rfl tail
  exact prepend ha H0 (loaded ha H0) (op := i0)
    rfl (by decide) eq0 rfl rfl rfl access0 tail

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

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

  have allowed : x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      x = ⟨false,addr (a.state+48),8⟩ ∨ reset m a ∧ x = ⟨true,addr (dest m a),8⟩ := by
    unfold accesses at hraw
    split at hraw
    · rename_i yes
      simp only [clearData,exitData,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hraw
      rcases hraw with h|h|h|h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨yes,h⟩))
      · exact .inr (.inl h)
      · exact .inl h
    · simp only [exitData,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hraw
      rcases hraw with h|h|h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inl h
  rcases allowed with rfl | rfl | rfl | ⟨yes,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (within_of_add he.outFits (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.stateFit (EpochReset.layout he kind).1 (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr ⟨yes,within_of_add (EpochReset.fits he kind) (List.mem_range.mp hj)⟩

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · unfold trace
    split <;> simp [clearLog,lastLog,stepBound]
  · simp only [trace, List.cons_append, List.map_cons, observe, ne_eq, List.cons_ne_nil, not_false_eq_true]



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
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change EpochReset.result kind m a (f.regs.get .rax).toNat f.mem.read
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
  have same := EpochReset.same (k := kind) hm he
  simp only [trace,accesses,clearLog,lastLog,clearData,exitData,reset,dest,EpochReset.reset,
    EpochReset.destination,EpochReset.delta,same,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.ProcessEth1DataReset.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x24000, 0x28000, 0x30000, 0x1be8, 4096, 4096⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.config)).set .rdx
      (addr args.scratch)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
  have above (p : Val) (h : Writable mem.read args p) : 0x20038 ≤ p.toNat := by
    rcases h with h|⟨_,h⟩
    · exact Nat.le_trans (by decide : 0x20038 ≤ 0x30000) h.1
    · exact Nat.le_trans (Nat.le_add_right _ _) h.1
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
        rw [bodySize];bv_omega
      · change ¬Within 0x20038 0x1be8 p
        unfold Within
        omega
      · intro bad
        have := above p bad
        omega
    · intro p hp
      have := above p hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize];bv_omega

end Lantern.X86_64.ProcessEth1DataReset
