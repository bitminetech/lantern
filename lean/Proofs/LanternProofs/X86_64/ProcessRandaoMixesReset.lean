import LanternReference.ProcessRandaoMixesReset
import LanternModels.X86_64.lantern_process_randao_mixes_resetImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProcessRandaoMixesReset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProcessRandaoMixesReset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.EpochReset (Write slot)
open Lantern.Reference.ComputeEpochAtSlot (log2SlotsPerEpoch)

def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_process_randao_mixes_reset.bytes0
  | .minimal => lantern_process_randao_mixes_reset.bytes1

abbrev stepBound (_m : Memory) (_a : Args) : Nat := 18

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec
private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 48 }), 4⟩
private def i1 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i2 : Instr := ⟨.lea .q .rdx { base := some .rax, disp := 1 }, 4⟩
private def i3 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
private def i4 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 5), 4⟩
private def i5 (p : Preset) : Instr := ⟨.bin .and .q (.reg .rax) (.imm (addr (((period p).toNat - 1)*32))), 6⟩
private def i6 (p : Preset) : Instr := ⟨.bin .and .q (.reg .rdx) (.imm (addr (((period p).toNat - 1)*32))), 7⟩
private def i7 (p : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, index := some .rax, disp := addr (offset p + 0) }), 8⟩
private def i8 (p : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, index := some .rax, disp := addr (offset p + 8) }), 8⟩
private def i9 (p : Preset) : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, index := some .rax, disp := addr (offset p + 16) }), 8⟩
private def i10 (p : Preset) : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, index := some .rax, disp := addr (offset p + 24) }), 8⟩
private def i11 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .rdx, disp := addr (offset p + 0) }) (.reg .r8), 8⟩
private def i12 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .rdx, disp := addr (offset p + 8) }) (.reg .r9), 8⟩
private def i13 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .rdx, disp := addr (offset p + 16) }) (.reg .r10), 8⟩
private def i14 (p : Preset) : Instr := ⟨.mov .q (.mem { base := some .rdi, index := some .rdx, disp := addr (offset p + 24) }) (.reg .r11), 8⟩
private def i15 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x47, 0x30]),
   (4, (i1 p), (if p = .mainnet then [0x48, 0xc1, 0xe8, 0x5] else [0x48, 0xc1, 0xe8, 0x3])),
   (8, i2, [0x48, 0x8d, 0x50, 0x1]),
   (12, i3, [0x48, 0xc1, 0xe0, 0x5]),
   (16, i4, [0x48, 0xc1, 0xe2, 0x5]),
   (20, (i5 p), (if p = .mainnet then [0x48, 0x25, 0xe0, 0xff, 0x1f, 0x0] else [0x48, 0x25, 0xe0, 0x7, 0x0, 0x0])),
   (26, (i6 p), (if p = .mainnet then [0x48, 0x81, 0xe2, 0xe0, 0xff, 0x1f, 0x0] else [0x48, 0x81, 0xe2, 0xe0, 0x7, 0x0, 0x0])),
   (33, (i7 p), (if p = .mainnet then [0x4c, 0x8b, 0x84, 0x7, 0x48, 0x1, 0x8, 0x0] else [0x4c, 0x8b, 0x84, 0x7, 0x48, 0x11, 0x0, 0x0])),
   (41, (i8 p), (if p = .mainnet then [0x4c, 0x8b, 0x8c, 0x7, 0x50, 0x1, 0x8, 0x0] else [0x4c, 0x8b, 0x8c, 0x7, 0x50, 0x11, 0x0, 0x0])),
   (49, (i9 p), (if p = .mainnet then [0x4c, 0x8b, 0x94, 0x7, 0x58, 0x1, 0x8, 0x0] else [0x4c, 0x8b, 0x94, 0x7, 0x58, 0x11, 0x0, 0x0])),
   (57, (i10 p), (if p = .mainnet then [0x4c, 0x8b, 0x9c, 0x7, 0x60, 0x1, 0x8, 0x0] else [0x4c, 0x8b, 0x9c, 0x7, 0x60, 0x11, 0x0, 0x0])),
   (65, (i11 p), (if p = .mainnet then [0x4c, 0x89, 0x84, 0x17, 0x48, 0x1, 0x8, 0x0] else [0x4c, 0x89, 0x84, 0x17, 0x48, 0x11, 0x0, 0x0])),
   (73, (i12 p), (if p = .mainnet then [0x4c, 0x89, 0x8c, 0x17, 0x50, 0x1, 0x8, 0x0] else [0x4c, 0x89, 0x8c, 0x17, 0x50, 0x11, 0x0, 0x0])),
   (81, (i13 p), (if p = .mainnet then [0x4c, 0x89, 0x94, 0x17, 0x58, 0x1, 0x8, 0x0] else [0x4c, 0x89, 0x94, 0x17, 0x58, 0x11, 0x0, 0x0])),
   (89, (i14 p), (if p = .mainnet then [0x4c, 0x89, 0x9c, 0x17, 0x60, 0x1, 0x8, 0x0] else [0x4c, 0x89, 0x9c, 0x17, 0x60, 0x11, 0x0, 0x0])),
   (97, i15, [0x48, 0xc7, 0x1, 0x0, 0x0, 0x0, 0x0]),
   (104, zeroStatus, [0x31, 0xc0]),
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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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


private theorem putResult {s : Cpu} (h : s.ms = none) :
    X86.step i15 s = (s.writeMem .q (s.regs.get .rcx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i2Step {s : Cpu} (h : s.ms = none) :
    let v := s.regs.get .rax + 1
    X86.step i2 s = (s.setReg .q .rdx v).setRip (s.rip + 4) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i2,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i5Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .rax &&& addr (((period p).toNat - 1)*32)
    X86.step (i5 p) s = ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip (s.rip + 6) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i6Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .rdx &&& addr (((period p).toNat - 1)*32)
    X86.step (i6 p) s = ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rdx v).setRip (s.rip + 7) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i6,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i7Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr (offset p + 0))
    X86.step (i7 p) s = (s.setReg .q .r8 v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i8Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr (offset p + 8))
    X86.step (i8 p) s = (s.setReg .q .r9 v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i9Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr (offset p + 16))
    X86.step (i9 p) s = (s.setReg .q .r10 v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i10Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr (offset p + 24))
    X86.step (i10 p) s = (s.setReg .q .r11 v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i11Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .r8
    X86.step (i11 p) s = (s.writeMem .q (s.regs.get .rdi + s.regs.get .rdx + addr (offset p + 0)) v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i12Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .r9
    X86.step (i12 p) s = (s.writeMem .q (s.regs.get .rdi + s.regs.get .rdx + addr (offset p + 8)) v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i12,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i13Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .r10
    X86.step (i13 p) s = (s.writeMem .q (s.regs.get .rdi + s.regs.get .rdx + addr (offset p + 16)) v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i13,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i14Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let v := s.regs.get .r11
    X86.step (i14 p) s = (s.writeMem .q (s.regs.get .rdi + s.regs.get .rdx + addr (offset p + 24)) v).setRip (s.rip + 8) := by
  intro v
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,v,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    let b := step i3 s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax <<< 5 := by
  intro b
  unfold b i3
  rw [step_shift_reg_nonzero .shl .q .rax _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 11#8 = 11 from rfl]

private theorem i4Step {s : Cpu} (h : s.ms = none) :
    let b := step i4 s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rdx = s.regs.get .rdx <<< 5 := by
  intro b
  unfold b i4
  rw [step_shift_reg_nonzero .shl .q .rdx _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 11#8 = 11 from rfl]


private def lastLog (e : Env) (_a : Args) : Log :=
  [(e.base+addr 97,i15),(e.base+addr 104,zeroStatus),(e.base+addr 106,returnInstr)]

private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem publish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} {old : Mem} (B : At e b 97 old)
    (bytes : bytesLoaded (imageBytes a.preset) e.base old) (hw : ∀ f, Write old.read a.out 0 f → Post m a 0 f) :
    Runs e m a b (lastLog e a) (exitData e a) := by
  obtain ⟨d,hd⟩ : ∃ d, d = step i15 b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus d := ⟨_,rfl⟩
  have out : b.regs.get .rcx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  have D : At e d 104 (old.writeSize .q (addr a.out) 0) := by
    rw [hd,putResult B.live,out]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];cases a.preset <;> rfl,
      by change b.mem.writeSize _ _ _ = _; rw [B.memory],B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha bytes a.out 0 he.outFits (by decide) (fun _ h => Or.inl h)
  obtain ⟨F,v,_⟩ := i66Write D hf
  have F' : At e f 106 (old.writeSize .q (addr a.out) 0) := by
    rw [show 106 = 104 + 2 from by cases a.preset <;> rfl]
    exact F
  have last := done he ha 106 (by cases a.preset <;> rfl) (by cases a.preset <;> decide) f F' img (by
    rw [v]; exact hw _ w)
  have clear := prepend ha D (D.memory.symm ▸ img) (op := zeroStatus) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) hf rfl rfl rfl (items := []) rfl last
  have acc : accessOf i15 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i15,Ea.addr,Ea.offset,out]
  exact prepend ha B (B.memory.symm ▸ bytes) (op := i15) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) hd rfl rfl rfl acc clear


def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 4,(i1 a.preset)) :: (e.base+addr 8,i2) :: (e.base+addr 12,i3) :: (e.base+addr 16,i4) :: (e.base+addr 20,(i5 a.preset)) :: (e.base+addr 26,(i6 a.preset)) :: (e.base+addr 33,(i7 a.preset)) :: (e.base+addr 41,(i8 a.preset)) :: (e.base+addr 49,(i9 a.preset)) :: (e.base+addr 57,(i10 a.preset)) :: (e.base+addr 65,(i11 a.preset)) :: (e.base+addr 73,(i12 a.preset)) :: (e.base+addr 81,(i13 a.preset)) :: (e.base+addr 89,(i14 a.preset)) :: lastLog e a

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: ⟨false,addr (mix m a false + 0),8⟩ :: ⟨false,addr (mix m a false + 8),8⟩ :: ⟨false,addr (mix m a false + 16),8⟩ :: ⟨false,addr (mix m a false + 24),8⟩ :: ⟨true,addr (mix m a true + 0),8⟩ :: ⟨true,addr (mix m a true + 8),8⟩ :: ⟨true,addr (mix m a true + 16),8⟩ :: ⟨true,addr (mix m a true + 24),8⟩ :: exitData e a

private theorem incWithin {p off : Nat} (h : off+8 ≤ 32) {q : Val}
    (hw : Within (p+off) 8 q) : Within p 32 q := by unfold Within at *;omega

private theorem pos (m : Memory) (a : Args) (b : Bool) (off : Nat) :
    addr a.state + addr (32*index m a b) + addr (offset a.preset + off) = addr (mix m a b + off) := by
  simp only [← BitVec.ofNat_add,mix,delta]
  apply congrArg addr
  omega

private theorem saveDigest {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (c11 : Cpu) (A11 : At e c11 65 e.cpu.mem)
    (idx11 : c11.regs.get .rdx = addr (32*index m a true))
    (val0 : c11.regs.get .r8 = addr (mixWord m a 0))
    (val1 : c11.regs.get .r9 = addr (mixWord m a 8))
    (val2 : c11.regs.get .r10 = addr (mixWord m a 16))
    (val3 : c11.regs.get .r11 = addr (mixWord m a 24))
    : Runs e m a c11 ((e.base+addr 65,(i11 a.preset)) :: (e.base+addr 73,(i12 a.preset)) :: (e.base+addr 81,(i13 a.preset)) :: (e.base+addr 89,(i14 a.preset)) :: lastLog e a)
      (⟨true,addr (mix m a true + 0),8⟩ :: ⟨true,addr (mix m a true + 8),8⟩ :: ⟨true,addr (mix m a true + 16),8⟩ :: ⟨true,addr (mix m a true + 24),8⟩ :: exitData e a) := by
  have arg0 : e.cpu.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have img11 : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  let old11 := e.cpu.mem
  obtain ⟨c12,h11⟩ : ∃ b, b = step (i11 a.preset) c11 := ⟨_,rfl⟩
  have ptr11 : c11.regs.get .rdi + c11.regs.get .rdx + addr (offset a.preset + 0) =
      addr (mix m a true + 0) := by
    rw [(A11.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx11]
    exact pos ..
  have acc11 : accessOf (i11 a.preset) c11 = [⟨true,addr (mix m a true + 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i11,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr11] <;> exact ptr11
  let old12 := old11.writeSize .q (addr (mix m a true + 0)) (addr (mixWord m a 0))
  have value11 : c11.regs.get .r8 = addr (mixWord m a 0) := by
    exact val0
  have A12 : At e c12 73 old12 := by
    rw [h11,i11Step _ A11.live,ptr11,value11]
    exact ⟨A11.live,by rw [Cpu.setRip_rip,A11.pc,BitVec.add_assoc]; rfl,
      by change c11.mem.writeSize _ _ _ = _; rw [A11.memory],A11.regs,A11.direction,A11.fp⟩
  obtain ⟨img12,w0⟩ := write ha img11 (mix m a true + 0) (mixWord m a 0)
    (wordLayout he true (by decide : 0+8 ≤ 32) (by decide)).1 (GetCurrentEpoch.u64At_lt _ _)
    (fun _ h => Or.inr (incWithin (by decide : 0+8 ≤ 32) h))
  have idx12 : c12.regs.get .rdx = addr (32*index m a true) := by
    rw [h11,i11Step _ A11.live];exact idx11
  obtain ⟨c13,h12⟩ : ∃ b, b = step (i12 a.preset) c12 := ⟨_,rfl⟩
  have ptr12 : c12.regs.get .rdi + c12.regs.get .rdx + addr (offset a.preset + 8) =
      addr (mix m a true + 8) := by
    rw [(A12.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx12]
    exact pos ..
  have acc12 : accessOf (i12 a.preset) c12 = [⟨true,addr (mix m a true + 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i12,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr12] <;> exact ptr12
  let old13 := old12.writeSize .q (addr (mix m a true + 8)) (addr (mixWord m a 8))
  have value12 : c12.regs.get .r9 = addr (mixWord m a 8) := by
    rw [h11,i11Step _ A11.live]
    change c11.regs.get .r9 = _
    exact val1
  have A13 : At e c13 81 old13 := by
    rw [h12,i12Step _ A12.live,ptr12,value12]
    exact ⟨A12.live,by rw [Cpu.setRip_rip,A12.pc,BitVec.add_assoc]; rfl,
      by change c12.mem.writeSize _ _ _ = _; rw [A12.memory],A12.regs,A12.direction,A12.fp⟩
  obtain ⟨img13,w1⟩ := write ha img12 (mix m a true + 8) (mixWord m a 8)
    (wordLayout he true (by decide : 8+8 ≤ 32) (by decide)).1 (GetCurrentEpoch.u64At_lt _ _)
    (fun _ h => Or.inr (incWithin (by decide : 8+8 ≤ 32) h))
  have idx13 : c13.regs.get .rdx = addr (32*index m a true) := by
    rw [h12,i12Step _ A12.live];exact idx12
  obtain ⟨c14,h13⟩ : ∃ b, b = step (i13 a.preset) c13 := ⟨_,rfl⟩
  have ptr13 : c13.regs.get .rdi + c13.regs.get .rdx + addr (offset a.preset + 16) =
      addr (mix m a true + 16) := by
    rw [(A13.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx13]
    exact pos ..
  have acc13 : accessOf (i13 a.preset) c13 = [⟨true,addr (mix m a true + 16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr13] <;> exact ptr13
  let old14 := old13.writeSize .q (addr (mix m a true + 16)) (addr (mixWord m a 16))
  have value13 : c13.regs.get .r10 = addr (mixWord m a 16) := by
    rw [h12,i12Step _ A12.live]
    change c12.regs.get .r10 = _
    rw [h11,i11Step _ A11.live]
    change c11.regs.get .r10 = _
    exact val2
  have A14 : At e c14 89 old14 := by
    rw [h13,i13Step _ A13.live,ptr13,value13]
    exact ⟨A13.live,by rw [Cpu.setRip_rip,A13.pc,BitVec.add_assoc]; rfl,
      by change c13.mem.writeSize _ _ _ = _; rw [A13.memory],A13.regs,A13.direction,A13.fp⟩
  obtain ⟨img14,w2⟩ := write ha img13 (mix m a true + 16) (mixWord m a 16)
    (wordLayout he true (by decide : 16+8 ≤ 32) (by decide)).1 (GetCurrentEpoch.u64At_lt _ _)
    (fun _ h => Or.inr (incWithin (by decide : 16+8 ≤ 32) h))
  have idx14 : c14.regs.get .rdx = addr (32*index m a true) := by
    rw [h13,i13Step _ A13.live];exact idx13
  obtain ⟨c15,h14⟩ : ∃ b, b = step (i14 a.preset) c14 := ⟨_,rfl⟩
  have ptr14 : c14.regs.get .rdi + c14.regs.get .rdx + addr (offset a.preset + 24) =
      addr (mix m a true + 24) := by
    rw [(A14.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx14]
    exact pos ..
  have acc14 : accessOf (i14 a.preset) c14 = [⟨true,addr (mix m a true + 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr14] <;> exact ptr14
  let old15 := old14.writeSize .q (addr (mix m a true + 24)) (addr (mixWord m a 24))
  have value14 : c14.regs.get .r11 = addr (mixWord m a 24) := by
    rw [h13,i13Step _ A13.live]
    change c13.regs.get .r11 = _
    rw [h12,i12Step _ A12.live]
    change c12.regs.get .r11 = _
    rw [h11,i11Step _ A11.live]
    change c11.regs.get .r11 = _
    exact val3
  have A15 : At e c15 97 old15 := by
    rw [h14,i14Step _ A14.live,ptr14,value14]
    exact ⟨A14.live,by rw [Cpu.setRip_rip,A14.pc,BitVec.add_assoc]; rfl,
      by change c14.mem.writeSize _ _ _ = _; rw [A14.memory],A14.regs,A14.direction,A14.fp⟩
  obtain ⟨img15,w3⟩ := write ha img14 (mix m a true + 24) (mixWord m a 24)
    (wordLayout he true (by decide : 24+8 ≤ 32) (by decide)).1 (GetCurrentEpoch.u64At_lt _ _)
    (fun _ h => Or.inr (incWithin (by decide : 24+8 ≤ 32) h))
  have before : e.cpu.mem.read = m := funext ha.2.memory
  rw [before] at w0
  have tail := publish he ha A15 img15 (fun _ z => after he w0 w1 w2 w3 z)
  have tail := prepend ha A14 (A14.memory.symm ▸ img14) (op := (i14 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h14 rfl rfl rfl acc14 tail
  have tail := prepend ha A13 (A13.memory.symm ▸ img13) (op := (i13 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h13 rfl rfl rfl acc13 tail
  have tail := prepend ha A12 (A12.memory.symm ▸ img12) (op := (i12 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h12 rfl rfl rfl acc12 tail
  have tail := prepend ha A11 (loaded ha A11) (op := (i11 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h11 rfl rfl rfl acc11 tail
  exact tail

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
      have hf := he.stateFit;have := (layout he false).1;unfold Fits at hf ⊢;omega)
  have acc0 : accessOf i0 s0 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,arg0]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨c2,h1⟩ : ∃ b, b = step (i1 a.preset) s7 := ⟨_,rfl⟩
  obtain ⟨l1,p1,m1,g1,d1,f1,r1⟩ := i1Step a.preset H7.live
  have A2 : At e c2 8 e.cpu.mem := by
    rw [h1]
    exact H7.same (len := 4) l1 p1 m1 (fun u hr _ _ _ _ _ => g1 u hr) d1 f1
  have epoch : c2.regs.get .rax = shifted m a false := by rw [h1,r1,set0,load0];rfl
  obtain ⟨c3,h2⟩ : ∃ b, b = step i2 c2 := ⟨_,rfl⟩
  have A3 : At e c3 12 e.cpu.mem := by
    rw [h2,i2Step A2.live]
    refine A2.same (len := 4) A2.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrdx rfl).elim
  have keep2rax : c3.regs.get .rax = c2.regs.get .rax := by
    rw [h2,i2Step A2.live];rfl
  have next : c3.regs.get .rdx = shifted m a true := by
    rw [h2,i2Step A2.live]
    change c2.regs.get .rax + 1 = _
    rw [epoch]
    rfl
  obtain ⟨c4,h3⟩ : ∃ b, b = step i3 c3 := ⟨_,rfl⟩
  obtain ⟨l3,p3,m3,g3,d3,f3,r3⟩ := i3Step A3.live
  have A4 : At e c4 16 e.cpu.mem := by
    rw [h3]
    exact A3.same (len := 4) l3 p3 m3 (fun u hr _ _ _ _ _ => g3 u hr) d3 f3
  obtain ⟨c5,h4⟩ : ∃ b, b = step i4 c4 := ⟨_,rfl⟩
  obtain ⟨l4,p4,m4,g4,d4,f4,r4⟩ := i4Step A4.live
  have A5 : At e c5 20 e.cpu.mem := by
    rw [h4]
    exact A4.same (len := 4) l4 p4 m4 (fun u _ _ hr _ _ _ => g4 u hr) d4 f4
  obtain ⟨c6,h5⟩ : ∃ b, b = step (i5 a.preset) c5 := ⟨_,rfl⟩
  have A6 : At e c6 26 e.cpu.mem := by
    rw [h5,i5Step _ A5.live]
    refine A5.same (len := 6) A5.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  have keep5rdx : c6.regs.get .rdx = c5.regs.get .rdx := by
    rw [h5,i5Step _ A5.live];rfl
  obtain ⟨c7,h6⟩ : ∃ b, b = step (i6 a.preset) c6 := ⟨_,rfl⟩
  have A7 : At e c7 33 e.cpu.mem := by
    rw [h6,i6Step _ A6.live]
    refine A6.same (len := 7) A6.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrdx rfl).elim
  have keep6rax : c7.regs.get .rax = c6.regs.get .rax := by
    rw [h6,i6Step _ A6.live];rfl
  have idx7 : c7.regs.get .rax = addr (32*index m a false) := by
    rw [keep6rax,h5,i5Step _ A5.live]
    change (c5.regs.get .rax &&& _) = _
    rw [h4,g4 _ (by decide),h3,r3,keep2rax,epoch]
    exact mulMask m a false
  have next7 : c7.regs.get .rdx = addr (32*index m a true) := by
    rw [h6,i6Step _ A6.live]
    change (c6.regs.get .rdx &&& _) = _
    rw [keep5rdx,h4,r4,h3,g3 _ (by decide),next]
    exact mulMask m a true
  obtain ⟨c8,h7⟩ : ∃ b, b = step (i7 a.preset) c7 := ⟨_,rfl⟩
  have A8 : At e c8 41 e.cpu.mem := by
    rw [h7,i7Step _ A7.live]
    refine A7.same (len := 8) A7.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  have ptr7 : c7.regs.get .rdi + c7.regs.get .rax + addr (offset a.preset + 0) =
      addr (mix m a false + 0) := by
    rw [(A7.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx7]
    exact pos ..
  have acc7 : accessOf (i7 a.preset) c7 = [⟨false,addr (mix m a false + 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr7] <;> exact ptr7
  have word7 : c8.regs.get .r8 = addr (mixWord m a 0) := by
    rw [h7,i7Step _ A7.live,ptr7,A7.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (wordLayout he false (by decide : 0+8 ≤ 32) (by decide)).1
  have idx8 : c8.regs.get .rax = addr (32*index m a false) := by
    rw [h7,i7Step _ A7.live];exact idx7
  obtain ⟨c9,h8⟩ : ∃ b, b = step (i8 a.preset) c8 := ⟨_,rfl⟩
  have A9 : At e c9 49 e.cpu.mem := by
    rw [h8,i8Step _ A8.live]
    refine A8.same (len := 8) A8.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  have ptr8 : c8.regs.get .rdi + c8.regs.get .rax + addr (offset a.preset + 8) =
      addr (mix m a false + 8) := by
    rw [(A8.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx8]
    exact pos ..
  have acc8 : accessOf (i8 a.preset) c8 = [⟨false,addr (mix m a false + 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr8] <;> exact ptr8
  have word8 : c9.regs.get .r9 = addr (mixWord m a 8) := by
    rw [h8,i8Step _ A8.live,ptr8,A8.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (wordLayout he false (by decide : 8+8 ≤ 32) (by decide)).1
  have idx9 : c9.regs.get .rax = addr (32*index m a false) := by
    rw [h8,i8Step _ A8.live];exact idx8
  obtain ⟨c10,h9⟩ : ∃ b, b = step (i9 a.preset) c9 := ⟨_,rfl⟩
  have A10 : At e c10 57 e.cpu.mem := by
    rw [h9,i9Step _ A9.live]
    refine A9.same (len := 8) A9.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  have ptr9 : c9.regs.get .rdi + c9.regs.get .rax + addr (offset a.preset + 16) =
      addr (mix m a false + 16) := by
    rw [(A9.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx9]
    exact pos ..
  have acc9 : accessOf (i9 a.preset) c9 = [⟨false,addr (mix m a false + 16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr9] <;> exact ptr9
  have word9 : c10.regs.get .r10 = addr (mixWord m a 16) := by
    rw [h9,i9Step _ A9.live,ptr9,A9.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (wordLayout he false (by decide : 16+8 ≤ 32) (by decide)).1
  have idx10 : c10.regs.get .rax = addr (32*index m a false) := by
    rw [h9,i9Step _ A9.live];exact idx9
  obtain ⟨c11,h10⟩ : ∃ b, b = step (i10 a.preset) c10 := ⟨_,rfl⟩
  have A11 : At e c11 65 e.cpu.mem := by
    rw [h10,i10Step _ A10.live]
    refine A10.same (len := 8) A10.live rfl rfl ?_ rfl rfl
    intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  have ptr10 : c10.regs.get .rdi + c10.regs.get .rax + addr (offset a.preset + 24) =
      addr (mix m a false + 24) := by
    rw [(A10.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arg0,idx10]
    exact pos ..
  have acc10 : accessOf (i10 a.preset) c10 = [⟨false,addr (mix m a false + 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,ptr10] <;> exact ptr10
  have word10 : c11.regs.get .r11 = addr (mixWord m a 24) := by
    rw [h10,i10Step _ A10.live,ptr10,A10.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (wordLayout he false (by decide : 24+8 ≤ 32) (by decide)).1
  have idx11 : c11.regs.get .rdx = addr (32*index m a true) := by
    rw [h10,i10Step _ A10.live]
    change c10.regs.get .rdx = _
    rw [h9,i9Step _ A9.live]
    change c9.regs.get .rdx = _
    rw [h8,i8Step _ A8.live]
    change c8.regs.get .rdx = _
    rw [h7,i7Step _ A7.live]
    change c7.regs.get .rdx = _
    exact next7
  have v1 : c11.regs.get .r8 = addr (mixWord m a 0) := by
    rw [h10,i10Step _ A10.live]
    change c10.regs.get .r8 = _
    rw [h9,i9Step _ A9.live]
    change c9.regs.get .r8 = _
    rw [h8,i8Step _ A8.live]
    change c8.regs.get .r8 = _
    exact word7
  have v2 : c11.regs.get .r9 = addr (mixWord m a 8) := by
    rw [h10,i10Step _ A10.live]
    change c10.regs.get .r9 = _
    rw [h9,i9Step _ A9.live]
    change c9.regs.get .r9 = _
    exact word8
  have v3 : c11.regs.get .r10 = addr (mixWord m a 16) := by
    rw [h10,i10Step _ A10.live]
    change c10.regs.get .r10 = _
    exact word9
  have v4 : c11.regs.get .r11 = addr (mixWord m a 24) := by
    exact word10
  have tail := saveDigest he ha c11 A11 idx11 v1 v2 v3 v4
  have tail := prepend ha A10 (loaded ha A10) (op := (i10 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h10 rfl rfl rfl acc10 tail
  have tail := prepend ha A9 (loaded ha A9) (op := (i9 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h9 rfl rfl rfl acc9 tail
  have tail := prepend ha A8 (loaded ha A8) (op := (i8 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h8 rfl rfl rfl acc8 tail
  have tail := prepend ha A7 (loaded ha A7) (op := (i7 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h7 rfl rfl rfl acc7 tail
  have tail := prepend ha A6 (loaded ha A6) (op := (i6 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h6 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha A5 (loaded ha A5) (op := (i5 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h5 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha A4 (loaded ha A4) (op := i4)
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h4 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha A3 (loaded ha A3) (op := i3)
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h3 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha A2 (loaded ha A2) (op := i2)
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h2 rfl rfl rfl (items := []) rfl tail
  have tail := prepend ha H7 (loaded ha H7) (op := (i1 a.preset))
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) h1 rfl rfl rfl (items := []) rfl tail
  exact prepend ha H0 (loaded ha H0) (op := i0)
    (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq0 rfl rfl rfl acc0 tail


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

  simp only [accesses,exitData,List.mem_cons,List.not_mem_nil,or_false] at hraw
  rcases hraw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.stateFit (layout he false).1 (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hd := (layout he false).2.1
    change Within a.state a.stateBytes (addr (mix m a false + 0) + addr j)
    unfold mix
    rw [Nat.add_assoc a.state]
    exact fieldWithin he.stateFit (by omega : delta m a false + 0 + 8 ≤ a.stateBytes) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hd := (layout he false).2.1
    change Within a.state a.stateBytes (addr (mix m a false + 8) + addr j)
    unfold mix
    rw [Nat.add_assoc a.state]
    exact fieldWithin he.stateFit (by omega : delta m a false + 8 + 8 ≤ a.stateBytes) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hd := (layout he false).2.1
    change Within a.state a.stateBytes (addr (mix m a false + 16) + addr j)
    unfold mix
    rw [Nat.add_assoc a.state]
    exact fieldWithin he.stateFit (by omega : delta m a false + 16 + 8 ≤ a.stateBytes) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hd := (layout he false).2.1
    change Within a.state a.stateBytes (addr (mix m a false + 24) + addr j)
    unfold mix
    rw [Nat.add_assoc a.state]
    exact fieldWithin he.stateFit (by omega : delta m a false + 24 + 8 ≤ a.stateBytes) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin (fits he true) (by decide : 0+8 ≤ 32) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin (fits he true) (by decide : 8+8 ≤ 32) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin (fits he true) (by decide : 16+8 ≤ 32) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin (fits he true) (by decide : 24+8 ≤ 32) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (within_of_add he.outFits (List.mem_range.mp hj))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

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
  · simp [trace,lastLog,stepBound]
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
  have eq := same hm he
  simp only [trace,accesses,lastLog,exitData,eq,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.ProcessRandaoMixesReset.ControlTrace machine controlExecution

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
    rcases h with h|h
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

end Lantern.X86_64.ProcessRandaoMixesReset
