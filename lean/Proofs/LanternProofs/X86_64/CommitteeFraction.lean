import LanternReference.GetMaxPayloadGasLimit
import LanternReference.CommitteeFraction
import LanternModels.X86_64.lantern_committee_fractionImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.CommitteeFraction

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeFraction Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_committee_fraction.bytes0
  | .minimal => lantern_committee_fraction.bytes1


abbrev stepBound (_ : Memory) (_ : Args) := 11

private def i0 : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
private def i6 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (ComputeEpochAtSlot.log2SlotsPerEpoch p))), 4⟩
private def i10 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
private def i13 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
private def i16 : Instr := ⟨.jcc .b 14, 2⟩
private def i18 : Instr := ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩
private def i23 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def i26 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩
private def i29 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def i31 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36
private def i32 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
private def i37 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x49, 0x89, 0xd0]),
   (3, i3, [0x48, 0x8b, 0x7]),
   (6, i6 p, [0x48, 0xc1, 0xe8, if p = .mainnet then 5 else 3]),
   (10, i10, [0x48, 0x8b, 0xe]),
   (13, i13, [0x48, 0xf7, 0xe1]),
   (16, i16, [0x72, 0xe]),
   (18, i18, [0xb9, 0x64, 0x0, 0x0, 0x0]),
   (23, i23, [0x48, 0xf7, 0xf1]),
   (26, i26, [0x49, 0x89, 0x0]),
   (29, i29, [0x31, 0xc0]),
   (31, i31, [0xc3]),
   (32, i32, [0xb8, 0x4, 0x0, 0x0, 0x0]),
   (37, i37, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 38 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → g ≠ .rcx → g ≠ .r9 → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → g ≠ .rcx → g ≠ .r9 → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hx hd he8 h9 h10 => (regs g hg hc hx hd he8 h9 h10).trans (h.regs g hg hc hx hd he8 h9 h10),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step i29 s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i29, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step i31 s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i31, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Preset} (h : Image p e) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step i26 s =
      (s.writeMem .q (s.regs.get .r8) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i26, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image p e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (a : Args) (v : Option Nat) :=
  match v with
  | none => e.cpu.mem
  | some n => e.cpu.mem.writeSize .q (addr a.out) (addr n)

private def status (v : Option Nat) : Nat := if v.isSome then Status.OK else Status.INVALID_OVERFLOW

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Option Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = status v ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded (imageBytes a.preset) e.base (output e a v) := by
  have hcode : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2


private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 38) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Option Nat} {rest : Log} {remaining : List DataAccess}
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
    (v : Option Nat) (i : Nat) (op : instrAt a.preset i = some i31) (bound : i+1 ≤ 38)
    (s : Cpu) (p : At e s i (output e a v)) (zero : (s.regs.get .rax).toNat = status v) :
    Runs e a s v [(e.base + addr i,i31)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    cases v with
    | none => rfl
    | some n => exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step i31 s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rsi ∧ g ≠ .rdx ∧ g ≠ .rdi ∧ g ≠ .rcx ∧ g ≠ .r9 ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2)
  have post : (f.regs.get .rax).toNat = status v :=
    (congrArg BitVec.toNat (gf .rax (by decide))).trans zero
  have loadedOut : bytesLoaded (imageBytes a.preset) e.base (output e a v) := by
    cases v with
    | none => exact ha.1.loaded ▸ ha.2.loaded
    | some n => exact afterStore he ha n
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loadedOut) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,i31)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step i26 s)
    (val : s.regs.get .rax = addr v) (outArg : s.regs.get .r8 = addr a.out) :
    At e b (i+3) (output e a v) ∧ accessOf i26 s = [⟨true,addr a.out,8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+26,i26),(e.base+29,i29),(e.base+31,i31)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 26 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) (outArg : b.regs.get .r8 = addr a.out) :
    Runs e a b (some v) (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i26 b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step i29 c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 26 v b c B hc val outArg
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha (some v) 31 rfl (by decide) d D (by rw [z];rfl)
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear



private def failLog (e : Env) : Log := [(e.base+32,i32),(e.base+37,i37)]

private theorem fail {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 32 e.cpu.mem) :
    Runs e a b none (failLog e) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  let c := step i32 b
  have live : b.stopped = false := by simp [Cpu.stopped,B.live]
  have op : c = (b.setReg .d .rax 4).setRip (b.rip+5) := by
    simp [c,X86.step,i32,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand]
    rfl
  have C : At e c 37 e.cpu.mem := by
    rw [op]
    refine B.same (len := 5) B.live rfl rfl ?_ rfl rfl
    intro g ng h1 h2 h3 h4 h5 h6
    cases g <;> first | rfl | contradiction
  have statusOk : (c.regs.get .rax).toNat = status none := by
    rw [op]
    rfl
  have last := done he ha none 37 rfl (by decide) c C statusOk
  exact prepend ha B (loaded ha B) (op := i32) rfl (by decide) rfl rfl rfl rfl (items := []) rfl last

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .r8 (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i10Step {s : Cpu} (h : s.ms = none) :
    X86.step i10 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s =
      let a := s.regs.get .rcx
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
        s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair
        .q pair.1 pair.2).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [i13,X86.step,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q]

private theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s = (s.setReg .d .rcx 100).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl


private theorem i6Step (p : Preset) {s1 : Cpu} (hs1_live : s1.ms = none) :
    X86.step (i6 p) s1 =
      { s1 with
        regs := s1.regs.set .rax (s1.regs.get .rax >>> Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8)),
        flags := Flags.shiftFlags .shr .q (s1.getReg .q .rax)
          (s1.regs.get .rax >>> Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8))
          (Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8))
          (s1.oracle.bits s1.oracle.cursor)
          (s1.oracle.bits (s1.oracle.cursor + 1))
          (s1.oracle.bits (s1.oracle.cursor + 2)) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 3 },
        rip := s1.rip + 4#64 } := by
    have hs := step_shift_reg_nonzero (len := 4) .shr .q .rax
      (if p = .mainnet then 5#8 else 3#8) hs1_live (by cases p <;> decide)
    have eq : i6 p = ⟨.shift .shr .q (.reg .rax) (.imm8 (if p = .mainnet then 5#8 else 3#8)), 4⟩ := by cases p <;> rfl
    rw [eq,hs]
    have hgr : s1.getReg .q .rax = s1.regs.get .rax := by simp [Cpu.getReg]
    simp only [Value.writeView_q, trunc_q, hgr]

private theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let d := s.regs.get .rcx
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0; apply hrcx; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi]
    change Value.divPairU .q 0#64 (s.getReg .q .rax) (s.getReg .q .rcx) = _
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i23 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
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


private def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0)::(e.base+3,i3)::(e.base+6,i6 a.preset)::(e.base+10,i10)::
    (e.base+13,i13)::(e.base+16,i16)::
      if product m a < 2^64 then
        (e.base+18,i18)::(e.base+23,i23)::endLog e
      else failLog e

private def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.total,8⟩ :: ⟨false,addr a.percent,8⟩ ::
    if product m a < 2^64 then exitData e a else [⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem branchAt {e : Env} {u : Cpu} (h : At e u 16 e.cpu.mem)
    (P : Prop) [Decidable P] :
    At e {u with rip := if P then e.base+addr 32 else e.base+addr 18}
      (if P then 32 else 18) e.cpu.mem := by
  refine ⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩
  split <;> rfl

set_option maxHeartbeats 950000 in
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨s3,w0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  have h3 : At e s3 3 e.cpu.mem := by
    rw [w0,i0Step h0.live]
    refine h0.same (len := 3) h0.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s6,w3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  have h6 : At e s6 6 e.cpu.mem := by
    rw [w3,i3Step h3.live]
    refine h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s10,w6⟩ : ∃ t, t = step (i6 a.preset) s6 := ⟨_,rfl⟩
  have h10 : At e s10 10 e.cpu.mem := by
    rw [w6,i6Step a.preset h6.live]
    refine h6.same (len := 4) h6.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s13,w10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
  have h13 : At e s13 13 e.cpu.mem := by
    rw [w10,i10Step h10.live]
    refine h10.same (len := 3) h10.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s16,w13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have h16 : At e s16 16 e.cpu.mem := by
    rw [w13,i13Step h13.live]
    refine h13.same (len := 3) h13.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction

  have total : s3.regs.get .rdi = addr a.total := by
    rw [w0,i0Step h0.live];exact ha.2.argValues 0 (by simp [argsList])
  have percent : s10.regs.get .rsi = addr a.percent := by
    rw [w6,i6Step a.preset h6.live,w3,i3Step h3.live,w0,i0Step h0.live]
    exact ha.2.argValues 1 (by simp [argsList])
  have obs3 : accessOf i3 s3 = [⟨false,addr a.total,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,total]
  have obs10 : accessOf i10 s10 = [⟨false,addr a.percent,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset,percent]
  have t6 : s6.regs.get .rax = addr (u64At m a.total) := by
    rw [w3,i3Step h3.live,total,h3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.totalFit
  have x13 : s13.regs.get .rax = addr (weight m a) := by
    rw [w10,i10Step h10.live,w6,i6Step a.preset h6.live,t6]
    change addr (u64At m a.total) >>> Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) = _
    have eq : Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) =
        ComputeEpochAtSlot.log2SlotsPerEpoch a.preset := by cases a.preset <;> rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,eq,
      Nat.mod_eq_of_lt (weight_lt m a),Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
    rfl
  have y13 : s13.regs.get .rcx = addr (u64At m a.percent) := by
    rw [w10,i10Step h10.live,percent,h10.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.percentFit
  have flag16 : Cc.b.eval s16.flags = decide (¬(product m a < 2^64)) := by
    rw [w13,i13Step h13.live,x13,y13]
    change Value.mulOverflow .q (addr (weight m a)) (addr (u64At m a.percent)) = _
    unfold Value.mulOverflow Value.mulPair product
    rw [uval_q,uval_q,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (weight_lt m a),Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
    have hw := weight_lt m a
    have hb := SeenSize.u64At_lt m a.percent
    have hi : weight m a * u64At m a.percent / 2^64 < 2^64 := by
      have h : weight m a * u64At m a.percent ≤ (2^64-1)*(2^64-1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    change (addr (weight m a * u64At m a.percent / 2^64) != 0) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,bne_iff_ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi,show (0 : Val).toNat = 0 from rfl,Ne, Nat.div_eq_zero_iff_lt (by decide : 0 < 2^64)]
  obtain ⟨s18,w16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have fall16 : s16.rip + addr 2 = e.base + addr 18 := by rw [h16.pc,BitVec.add_assoc]; rfl
  have jump16 : s16.rip + addr 2 + 14 = e.base + addr 32 := by rw [fall16,BitVec.add_assoc]; rfl
  have canon16 : canonical (s16.rip + addr 2 + 14) = true := by
    rw [jump16]
    exact ((loaded ha h16).2 ⟨32,by rw [bodySize]; decide⟩).1
  have eq16 : s18 = {s16 with rip := if ¬(product m a < 2^64) then e.base+addr 32 else e.base+addr 18} := by
    rw [w16,i16,step_jcc .b _ h16.live (fun _ => canon16)]
    simp only [flag16,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump16,fall16]
  have h18 : At e s18 (if ¬(product m a < 2^64) then 32 else 18) e.cpu.mem := by
    rw [eq16]
    exact branchAt h16 _
  have regs18 : s18.regs = s16.regs := by rw [eq16]

  rw [ref_eq,trace,accesses]
  by_cases fits : product m a < 2^64
  case neg =>
    rw [ite_eq_right fits,ite_eq_right fits,ite_eq_right fits]
    rw [ite_eq_left fits] at h18
    have tail := fail he ha s18 h18
    have tail16 := prepend ha h16 (loaded ha h16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl tail
    have tail13 := prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail16
    have tail10 := prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl obs10 tail13
    have tail6 := prepend ha h6 (loaded ha h6) rfl (by change 6+4 ≤ 38;decide) w6 rfl rfl rfl (items := []) rfl tail10
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl obs3 tail6
    exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl (items := []) rfl tail3

  rw [ite_eq_left fits,ite_eq_left fits,ite_eq_left fits]
  rw [ite_eq_right (not_not_intro fits)] at h18
  have pair : Value.mulPair .q (addr (weight m a)) (addr (u64At m a.percent)) =
      (addr (product m a),0) := by
    unfold Value.mulPair
    rw [uval_q,uval_q,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (weight_lt m a),Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
    change (addr (product m a % 2^64), addr (product m a / 2^64)) = _
    rw [Nat.mod_eq_of_lt fits,Nat.div_eq_of_lt fits]
    rfl
  obtain ⟨s23,w18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  have h23 : At e s23 23 e.cpu.mem := by
    rw [w18,i18Step h18.live]
    refine h18.same (len := 5) h18.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction

  have high : s23.regs.get .rdx = 0 := by
    rw [w18,i18Step h18.live];change s18.regs.get .rdx = _
    rw [regs18,w13,i13Step h13.live,x13,y13]
    exact congrArg Prod.snd pair
  have low : s23.regs.get .rax = addr (product m a) := by
    rw [w18,i18Step h18.live]
    change s18.regs.get .rax = _
    rw [regs18,w13,i13Step h13.live,x13,y13]
    exact congrArg Prod.fst pair
  have divisor : s23.regs.get .rcx = 100 := by rw [w18,i18Step h18.live];rfl
  let s26 := step i23 s23
  have w23 : s26 = step i23 s23 := rfl
  obtain ⟨live,mem,pc,df,fp,res,keep⟩ := step_div_rcx s23 h23.live high (by rw [divisor];decide)
  have h26 : At e s26 26 e.cpu.mem :=
    h23.same (len := 3) live pc mem (fun g v1 _ v3 _ _ _ _ => keep g v1 v3) df fp
  rw [low,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at res
  have outArg : s26.regs.get .r8 = addr a.out := by
    rw [w23,keep _ (by decide) (by decide),w18,i18Step h18.live]
    change s18.regs.get .r8 = _
    rw [regs18,w13,i13Step h13.live,w10,i10Step h10.live,w6,i6Step a.preset h6.live,
       w3,i3Step h3.live,w0,i0Step h0.live]
    exact ha.2.argValues 2 (by simp [argsList])
  have tail := finish he ha s26 h26 (product m a / 100) res outArg
  have tail23 := prepend ha h23 (loaded ha h23) rfl (by decide) w23 rfl rfl rfl (items := []) rfl tail
  have tail18 := prepend ha h18 (loaded ha h18) rfl (by decide) w18 rfl rfl rfl (items := []) rfl tail23
  have tail16 := prepend ha h16 (loaded ha h16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl tail18
  have tail13 := prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail16
  have tail10 := prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl obs10 tail13
  have tail6 := prepend ha h6 (loaded ha h6) rfl (by change 6+4 ≤ 38;decide) w6 rfl rfl rfl (items := []) rfl tail10
  have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl obs3 tail6
  exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl (items := []) rfl tail3

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args)
    (x : DataAccess) (h : x ∈ accesses e m a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
    x = ⟨false,addr a.total,8⟩ ∨ x = ⟨false,addr a.percent,8⟩ := by
  unfold accesses at h
  split at h <;> simp [exitData] at h <;> grind

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image a.preset e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e m a x hraw with rfl | rfl | rfl | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (within_of_add he.totalFit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (within_of_add he.percentFit (List.mem_range.mp hj))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn



theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    unfold trace stepBound
    split <;> simp [failLog,endLog]
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have post : result m a (f.regs.get .rax).toNat f.mem.read := by
    unfold result
    rw [hs,mem]
    rw [ref_eq]
    by_cases fits : product m a < 2^64
    · rw [ite_eq_left fits]
      have h : product m a / 100 < 2^64 := by omega
      refine ⟨rfl,h,?_⟩
      exact (readLE_write8 e.cpu.mem a.out (addr (product m a / 100)) he.outFits).trans
        (show (addr (product m a / 100)).toNat = product m a / 100 from Nat.mod_eq_of_lt h)
    · rw [ite_eq_right fits];rfl
  have frame (q : Val) (hq : ¬Within a.out 8 q) : f.mem.read q = m q := by
    rw [mem]
    cases ref m a with
    | none => exact ha.2.memory q
    | some n => exact (unchanged (e := e) (v := n) he q hq).trans (ha.2.memory q)
  refine ⟨{ result := post
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => frame q hq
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

  unfold trace accesses
  rw [sameProduct he hm]
  simp only [endLog,failLog,exitData,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.CommitteeFraction.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes .mainnet)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.total)).set .rsi (addr args.percent)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, ((imageBytes .mainnet)).size, fetchAt ((imageBytes .mainnet)) (instrAt .mainnet) base, bytesLoaded ((imageBytes .mainnet)) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded ((imageBytes .mainnet)) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < ((imageBytes .mainnet)).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x22000 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < ((imageBytes .mainnet)).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.CommitteeFraction
