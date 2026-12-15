import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeCustody
import LanternModels.X86_64.lantern_node_custodyImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeCustody

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeCustody Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_node_custody.bytes0
  | .minimal => lantern_node_custody.bytes1

abbrev stepBound (_ : Memory) (a : Args) : Nat := 17*a.count+26

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec
private def i0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 4240 }), 7⟩
private def i10 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rsi), 3⟩
private def i13 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rsi, disp := 4248 }), 7⟩
private def i22 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
private def i25 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def i28 : Instr := ⟨.jcc .e (56), 2⟩
private def i30 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .r9, disp := 8 }), 4⟩
private def i34 : Instr := ⟨.jcc .ae (38), 2⟩
private def i36 : Instr := ⟨.mov .d (.reg .r11) (.imm (1)), 6⟩
private def i42 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r9, disp := 0 }), 3⟩
private def i45 (p : Preset) : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem { base := some .rdi, disp := if p == .mainnet then 524592 else 4400 }), 7⟩
private def i52 : Instr := ⟨.jcc .ae (20), 2⟩
private def i54 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 7), 4⟩
private def i58 (p : Preset) : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := if p == .mainnet then 524584 else 4392 }), 7⟩
private def i65 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩
private def i68 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdx, disp := 80 }), 4⟩
private def i72 : Instr := ⟨.jcc .b (81), 2⟩
private def i74 : Instr := ⟨.bin .add .q (.reg .r9) (.imm (136)), 7⟩
private def i81 : Instr := ⟨.un .dec .q (.reg .r10), 3⟩
private def i84 : Instr := ⟨.jmp (.rel (-61)), 2⟩
private def i86 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩
private def i89 : Instr := ⟨.jcc .e (54), 2⟩
private def i91 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rsi, disp := 1024 }), 7⟩
private def i98 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 1112 }), 7⟩
private def i105 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private def i108 : Instr := ⟨.jcc .e (51), 2⟩
private def i110 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i112 : Instr := ⟨.muldiv .div .q (.reg .r9), 3⟩
private def i115 : Instr := ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩
private def i118 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 1104 }), 7⟩
private def i125 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩
private def i128 : Instr := ⟨.cmov .b .q .r11 (.reg .r9), 4⟩
private def i132 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩
private def i135 : Instr := ⟨.cmov .a .q .r11 (.reg .r10), 4⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r11), 3⟩
private def emptyStore : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩
private def i155 : Instr := ⟨.mov .d (.reg .rax) (.imm (4)), 5⟩
private def i161 : Instr := ⟨.mov .d (.reg .rax) (.imm (60)), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x02]),
   (3, i3, [0x4c, 0x8b, 0x8e, 0x90, 0x10, 0x00, 0x00]),
   (10, i10, [0x49, 0x01, 0xf1]),
   (13, i13, [0x4c, 0x8b, 0x96, 0x98, 0x10, 0x00, 0x00]),
   (20, zeroStatus, [0x31, 0xc0]),
   (22, i22, [0x45, 0x31, 0xdb]),
   (25, i25, [0x4d, 0x85, 0xd2]),
   (28, i28, [0x74, 0x38]),
   (30, i30, [0x4d, 0x3b, 0x41, 0x08]),
   (34, i34, [0x73, 0x26]),
   (36, i36, [0x41, 0xbb, 0x01, 0x00, 0x00, 0x00]),
   (42, i42, [0x49, 0x8b, 0x11]),
   (45, (i45 p), if p == .mainnet then [0x48, 0x3b, 0x97, 0x30, 0x01, 0x08, 0x00] else [0x48, 0x3b, 0x97, 0x30, 0x11, 0x00, 0x00]),
   (52, i52, [0x73, 0x14]),
   (54, i54, [0x48, 0xc1, 0xe2, 0x07]),
   (58, (i58 p), if p == .mainnet then [0x48, 0x03, 0x97, 0x28, 0x01, 0x08, 0x00] else [0x48, 0x03, 0x97, 0x28, 0x11, 0x00, 0x00]),
   (65, i65, [0x48, 0x01, 0xfa]),
   (68, i68, [0x48, 0x03, 0x42, 0x50]),
   (72, i72, [0x72, 0x51]),
   (74, i74, [0x49, 0x81, 0xc1, 0x88, 0x00, 0x00, 0x00]),
   (81, i81, [0x49, 0xff, 0xca]),
   (84, i84, [0xeb, 0xc3]),
   (86, i86, [0x4d, 0x85, 0xdb]),
   (89, i89, [0x74, 0x36]),
   (91, i91, [0x4c, 0x8b, 0x96, 0x00, 0x04, 0x00, 0x00]),
   (98, i98, [0x4c, 0x8b, 0x8e, 0x58, 0x04, 0x00, 0x00]),
   (105, i105, [0x4d, 0x85, 0xc9]),
   (108, i108, [0x74, 0x33]),
   (110, i110, [0x31, 0xd2]),
   (112, i112, [0x49, 0xf7, 0xf1]),
   (115, i115, [0x49, 0x89, 0xc3]),
   (118, i118, [0x4c, 0x8b, 0x8e, 0x50, 0x04, 0x00, 0x00]),
   (125, i125, [0x4d, 0x39, 0xcb]),
   (128, i128, [0x4d, 0x0f, 0x42, 0xd9]),
   (132, i132, [0x4d, 0x39, 0xd3]),
   (135, i135, [0x4d, 0x0f, 0x47, 0xda]),
   (139, publish, [0x4c, 0x89, 0x19]),
   (142, zeroStatus, [0x31, 0xc0]),
   (144, returnInstr, [0xc3]),
   (145, emptyStore, [0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00]),
   (152, zeroStatus, [0x31, 0xc0]),
   (154, returnInstr, [0xc3]),
   (155, i155, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (160, returnInstr, [0xc3]),
   (161, i161, [0xb8, 0x3c, 0x00, 0x00, 0x00]),
   (166, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 167 := by cases p <;> decide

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
    memory.trans h.memory, fun g hg hc hd he8 h10 h11 => (regs g hg hc hd he8 h10 h11).trans (h.regs g hg hc hd he8 h10 h11),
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
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.preset) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 167) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 167)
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

private theorem step_div_r9 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hr9 : s.regs.get .r9 ≠ 0#64) :
    let d := s.regs.get .r9
    let s' := X86.step i112 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hcnz : (s.regs.get .r9).toNat ≠ 0 := by
    intro h0; apply hr9; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .r9)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .r9).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .r9).toNat)) := by
    rw [hhi]
    change Value.divPairU .q 0#64 (s.getReg .q .rax) (s.getReg .q .r9) = _
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .r9).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .r9).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i112 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .r9)) with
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
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rax .rdx (by decide)]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]


private theorem i54Step {s : Cpu} (h : s.ms = none) :
    let b := step (i54) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rdx = s.regs.get .rdx <<< (7 : Nat) := by
  intro b
  unfold b i54
  rw [step_shift_reg_nonzero .shl .q .rdx _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 7#8 = 7 from rfl]

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rdx + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rsi + addr 4240)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i10Step {s : Cpu} (h : s.ms = none) :
    X86.step i10 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rsi + addr 4248)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i22Step {s : Cpu} (h : s.ms = none) :
    X86.step i22 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r11 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s =
      (s.setReg .d .r11 (1#64)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s =
      (s.setReg .q .rdx ((s.mem.readSize .q (s.regs.get .r9 + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i58Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i58 p) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdx) ((s.mem.readSize .q (s.regs.get .rdi + addr (validatorsOffset p)))) s.flags)).setReg .q .rdx (s.regs.get .rdx + (s.mem.readSize .q (s.regs.get .rdi + addr (validatorsOffset p))))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i65Step {s : Cpu} (h : s.ms = none) :
    X86.step i65 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdx) (s.regs.get .rdi) s.flags)).setReg .q .rdx (s.regs.get .rdx + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i65,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) ((s.mem.readSize .q (s.regs.get .rdx + addr 80))) s.flags)).setReg .q .rax (s.regs.get .rax + (s.mem.readSize .q (s.regs.get .rdx + addr 80)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i74Step {s : Cpu} (h : s.ms = none) :
    X86.step i74 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (136#64) s.flags)).setReg .q .r9 (s.regs.get .r9 + 136#64)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i91Step {s : Cpu} (h : s.ms = none) :
    X86.step i91 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rsi + addr 1024)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i98Step {s : Cpu} (h : s.ms = none) :
    X86.step i98 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rsi + addr 1112)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i110Step {s : Cpu} (h : s.ms = none) :
    X86.step i110 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i115Step {s : Cpu} (h : s.ms = none) :
    X86.step i115 s =
      (s.setReg .q .r11 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i118Step {s : Cpu} (h : s.ms = none) :
    X86.step i118 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rsi + addr 1104)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i118,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s =
      (s.setReg .d .rax (4#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i161Step {s : Cpu} (h : s.ms = none) :
    X86.step i161 s =
      (s.setReg .d .rax (60#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i161,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i25Step {s : Cpu} (h : s.ms = none) :
    X86.step i25 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i86Step {s : Cpu} (h : s.ms = none) :
    X86.step i86 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r11) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i105Step {s : Cpu} (h : s.ms = none) :
    X86.step i105 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.mem.readSize .q (s.regs.get .r9 + addr 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i45Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i45 p) s =
      (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rdi + addr (validatorsOffset p+8))) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i125Step {s : Cpu} (h : s.ms = none) :
    X86.step i125 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .r9) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i132Step {s : Cpu} (h : s.ms = none) :
    X86.step i132 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i132,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl


private theorem i81Step {s : Cpu} (h : s.ms = none) :
    X86.step i81 s =
      ((s.setFlags {Flags.sub .q (s.regs.get .r10) 1 s.flags with cf := s.flags.cf}).setReg .q .r10
        (s.regs.get .r10 - 1)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem i128Step {s : Cpu} (h : s.ms = none) :
    X86.step i128 s =
      (s.setReg .q .r11 (if Cc.eval .b s.flags then s.regs.get .r9 else s.regs.get .r11)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i128,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]
  <;> split <;> rfl

private theorem i135Step {s : Cpu} (h : s.ms = none) :
    X86.step i135 s =
      (s.setReg .q .r11 (if Cc.eval .a s.flags then s.regs.get .r10 else s.regs.get .r11)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i135,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]
  <;> split <;> rfl

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rdx + addr 0))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rsi + addr 4240))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i10Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i10 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rsi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i13Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rsi + addr 4248))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i13Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i22Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (0) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i22Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (1#64) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = ((s.mem.readSize .q (s.regs.get .r9 + addr 0))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrdx rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i58Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i58 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (s.mem.readSize .q (s.regs.get .rdi + addr (validatorsOffset p)))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i58Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrdx rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i65Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i65 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + s.regs.get .rdi) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i65Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrdx rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+4) mem ∧ Cc.eval .b b.flags = decide (2^64 ≤ (s.regs.get .rax).toNat + (s.mem.readSize .q (s.regs.get .rdx + addr 80)).toNat) ∧
      b.regs.get .rax = (s.regs.get .rax + (s.mem.readSize .q (s.regs.get .rdx + addr 80))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i68Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_, ?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · simp only [Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cc.eval,Flags.add,Flags.addCF,uval_q]
    <;> rfl
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + 136#64) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i74Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i91Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i91 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rsi + addr 1024))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i91Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i98Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i98 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rsi + addr 1112))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i98Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i110Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i110 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i110Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrdx rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i115Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i115 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .rax) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i115Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i118Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i118 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rsi + addr 1104))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i118Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i155Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i155 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i155Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i161Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i161 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (60#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i161Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+4) mem ∧ Cc.eval .ae b.flags = decide ((s.mem.readSize .q (s.regs.get .r9 + addr 8)).toNat ≤ (s.regs.get .r8).toNat) ∧ b.regs = s.regs := by
  rw [hb,i30Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i45Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i45 p) s) :
    At e b (i+7) mem ∧ Cc.eval .ae b.flags = decide ((s.mem.readSize .q (s.regs.get .rdi + addr (validatorsOffset p+8))).toNat ≤ (s.regs.get .rdx).toNat) ∧ b.regs = s.regs := by
  rw [hb,i45Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i125Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i125 s) :
    At e b (i+3) mem ∧ Cc.eval .b b.flags = decide ((s.regs.get .r11).toNat < (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i125Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow ..

private theorem i132Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i132 s) :
    At e b (i+3) mem ∧ Cc.eval .a b.flags = decide ((s.regs.get .r10).toNat < (s.regs.get .r11).toNat) ∧ b.regs = s.regs := by
  rw [hb,i132Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i25Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r10 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i25Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r11 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i86Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i105Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i105 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r9 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i105Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i81Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i81 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 - 1) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i81Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i128Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i128 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (if Cc.eval .b s.flags then s.regs.get .r9 else s.regs.get .r11) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i128Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i135Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i135 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (if Cc.eval .a s.flags then s.regs.get .r10 else s.regs.get .r11) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i135Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump84 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 84 e.cpu.mem) (ht : t = step i84 s) :
    At e t 25 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-61) = e.base + addr 25 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-61)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨25,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i84,step_jmp_rel (-61) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem jump28 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 28 e.cpu.mem) (ht : t = step i28 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 86 else 30) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 30 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (56) = e.base + addr 86 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (56)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨86,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 86 else e.base+addr 30} := by
    rw [ht,i28,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump34 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 34 e.cpu.mem) (ht : t = step i34 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 74 else 36) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 36 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (38) = e.base + addr 74 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (38)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨74,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 74 else e.base+addr 36} := by
    rw [ht,i34,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump52 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 52 e.cpu.mem) (ht : t = step i52 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 74 else 54) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 54 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 74 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨74,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 74 else e.base+addr 54} := by
    rw [ht,i52,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump72 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 72 e.cpu.mem) (ht : t = step i72 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 155 else 74) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 74 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (81) = e.base + addr 155 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (81)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨155,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 155 else e.base+addr 74} := by
    rw [ht,i72,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump89 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 89 e.cpu.mem) (ht : t = step i89 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 145 else 91) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 91 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (54) = e.base + addr 145 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (54)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨145,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 145 else e.base+addr 91} := by
    rw [ht,i89,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump108 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 108 e.cpu.mem) (ht : t = step i108 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 161 else 110) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 110 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (51) = e.base + addr 161 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (51)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨161,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 161 else e.base+addr 110} := by
    rw [ht,i108,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def exitData (e : Env) (a : Args) := ⟨true,addr a.out,8⟩ :: returnData e

private theorem outPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rcx = addr a.out :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 3 (by simp [argsList]))

private theorem nodePtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.node :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 1 (by simp [argsList]))

private theorem statePtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdi = addr a.state :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 0 (by simp [argsList]))

def overflowLog (e : Env) : Log := (e.base+addr 155,i155) :: (e.base+addr 160,returnInstr) :: []

private theorem overflowExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {s : Cpu} (h : At e s 155 e.cpu.mem)
    (bad : Answer.overflow = decode (ref m a)) : Runs e m a s (overflowLog e) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step i155 s := ⟨_,rfl⟩
  obtain ⟨H,z,_⟩ := i155Write h ht
  have ret := done he ha 160 rfl (by decide) t H (ha.1.loaded ▸ ha.2.loaded) (by
    rw [z,funext ha.2.memory]
    unfold Post result
    rw [← bad]
    exact ⟨⟨rfl,fun _ => rfl⟩,fun _ _ => rfl⟩)
  exact prepend ha h (loaded ha h) rfl (by decide) ht rfl rfl rfl (items := []) rfl ret

def invalidLog (e : Env) : Log := (e.base+addr 161,i161) :: (e.base+addr 166,returnInstr) :: []

private theorem invalidExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {s : Cpu} (h : At e s 161 e.cpu.mem)
    (bad : Answer.invalid = decode (ref m a)) : Runs e m a s (invalidLog e) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step i161 s := ⟨_,rfl⟩
  obtain ⟨H,z,_⟩ := i161Write h ht
  have ret := done he ha 166 rfl (by decide) t H (ha.1.loaded ▸ ha.2.loaded) (by
    rw [z,funext ha.2.memory]
    unfold Post result
    rw [← bad]
    exact ⟨⟨rfl,fun _ => rfl⟩,fun _ _ => rfl⟩)
  exact prepend ha h (loaded ha h) rfl (by decide) ht rfl rfl rfl (items := []) rfl ret

private theorem publishStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publish,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def successLog (e : Env) : Log := (e.base+addr 139,publish) :: (e.base+addr 142,zeroStatus) :: (e.base+addr 144,returnInstr) ::
      []

private theorem successExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 139 e.cpu.mem)
    (v : Nat) (bound : v < 2^64) (val : b.regs.get .r11 = addr v)
    (correct : Answer.ok v = decode (ref m a)) : Runs e m a b (successLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  have out := outPtr ha B
  have C : At e c 142 (e.cpu.mem.writeSize .q (addr a.out) (addr v)) := by
    rw [hc,publishStep B.live,out,val]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨image,word⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out v
    he.outFits bound (fun _ h => h)
  obtain ⟨D,z,_⟩ := i20Write C hd
  have last := done he ha 144 rfl (by decide) d D image (by
    rw [z]
    unfold Post result
    rw [← correct]
    exact ⟨⟨rfl,word.holds⟩,fun p hp => (word.frame p hp).trans (ha.2.memory p)⟩)
  have clear := prepend ha C (C.memory.symm ▸ image) rfl (by decide) hd rfl rfl rfl (items := []) rfl last
  have w : accessOf publish b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem emptyStoreStep {s : Cpu} (h : s.ms = none) :
    X86.step emptyStore s = (s.writeMem .q (s.regs.get .rcx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,emptyStore,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def emptyLog (e : Env) : Log := (e.base+addr 145,emptyStore) :: (e.base+addr 152,zeroStatus) :: (e.base+addr 154,returnInstr) ::
      []

private theorem emptyExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 145 e.cpu.mem)

    (correct : Answer.ok 0 = decode (ref m a)) : Runs e m a b (emptyLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step emptyStore b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  have out := outPtr ha B
  have C : At e c 152 (e.cpu.mem.writeSize .q (addr a.out) (addr 0)) := by
    rw [hc,emptyStoreStep B.live,out]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨image,word⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out 0
    he.outFits (by decide) (fun _ h => h)
  obtain ⟨D,z,_⟩ := i20Write C hd
  have last := done he ha 154 rfl (by decide) d D image (by
    rw [z]
    unfold Post result
    rw [← correct]
    exact ⟨⟨rfl,word.holds⟩,fun p hp => (word.frame p hp).trans (ha.2.memory p)⟩)
  have clear := prepend ha C (C.memory.symm ▸ image) rfl (by decide) hd rfl rfl rfl (items := []) rfl last
  have w : accessOf emptyStore b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,emptyStore,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear


def pathEnd (e : Env) (m : Memory) (a : Args) (l : Bool) : Log :=
  (e.base+addr 86,i86) :: (e.base+addr 89,i89) :: (if l then (e.base+addr 91,i91) :: (e.base+addr 98,i98) :: (e.base+addr 105,i105) ::
      (e.base+addr 108,i108) :: (if divisor m a = 0 then invalidLog e
    else (e.base+addr 110,i110) :: (e.base+addr 112,i112) :: (e.base+addr 115,i115) ::
      (e.base+addr 118,i118) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) ::
      (e.base+addr 132,i132) :: (e.base+addr 135,i135) :: successLog e) else emptyLog e)

def pathAdvance (e : Env) (tail : Log) : Log := (e.base+addr 74,i74) :: (e.base+addr 81,i81) :: (e.base+addr 84,i84) ::
      tail

def pathBody (e : Env) (m : Memory) (a : Args) (i b : Nat)
    (next live inc : Log) : Log :=
  (e.base+addr 30,i30) :: (e.base+addr 34,i34) :: (if active m a i then (e.base+addr 36,i36) :: (e.base+addr 42,i42) :: (e.base+addr 45,(i45 a.preset)) ::
      (e.base+addr 52,i52) :: (if index m a i < a.size then
    (e.base+addr 54,i54) :: (e.base+addr 58,(i58 a.preset)) :: (e.base+addr 65,i65) ::
      (e.base+addr 68,i68) :: (e.base+addr 72,i72) :: (if b+balance m a (index m a i) < 2^64 then inc else overflowLog e)
    else live) else next)

def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Nat → Bool → Log
  | _, 0, _, l => (e.base+addr 25,i25) :: (e.base+addr 28,i28) :: pathEnd e m a l
  | i, n+1, b, l => (e.base+addr 25,i25) :: (e.base+addr 28,i28) :: pathBody e m a i b
      (pathAdvance e (path e m a (i+1) n b l))
      (pathAdvance e (path e m a (i+1) n b true))
      (pathAdvance e (path e m a (i+1) n (b+balance m a (index m a i)) true))

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 10,i10) ::
      (e.base+addr 13,i13) :: (e.base+addr 20,zeroStatus) :: (e.base+addr 22,i22) ::
      path e m a 0 a.count 0 false


def itemsEnd (e : Env) (m : Memory) (a : Args) (l : Bool) : List DataAccess :=
  (if l then ⟨false,addr (a.node+1024),8⟩ :: ⟨false,addr (a.node+1112),8⟩ :: (if divisor m a = 0 then returnData e
    else ⟨false,addr (a.node+1104),8⟩ :: exitData e a) else exitData e a)

def itemsAdvance (_e : Env) (tail : List DataAccess) : List DataAccess := tail

def itemsBody (e : Env) (m : Memory) (a : Args) (i b : Nat)
    (next live inc : List DataAccess) : List DataAccess :=
  ⟨false,addr (proposer a i+8),8⟩ :: (if active m a i then ⟨false,addr (proposer a i+0),8⟩ :: ⟨false,addr (a.state+(validatorsOffset a.preset+8)),8⟩ :: (if index m a i < a.size then
    ⟨false,addr (a.state+validatorsOffset a.preset),8⟩ :: ⟨false,addr (row a (index m a i)+80),8⟩ :: (if b+balance m a (index m a i) < 2^64 then inc else returnData e)
    else live) else next)

def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → Nat → Bool → List DataAccess
  | _, 0, _, l => itemsEnd e m a l
  | i, n+1, b, l => itemsBody e m a i b
      (itemsAdvance e (items e m a (i+1) n b l))
      (itemsAdvance e (items e m a (i+1) n b true))
      (itemsAdvance e (items e m a (i+1) n (b+balance m a (index m a i)) true))

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.epoch),8⟩ :: ⟨false,addr (a.node+4240),8⟩ :: ⟨false,addr (a.node+4248),8⟩ ::
      items e m a 0 a.count 0 false


private theorem maxVal (x y : Nat) : (if decide (x < y) then addr y else addr x) = addr (max x y) := by
  simp only [decide_eq_true_eq,Nat.max_def]
  split <;> split <;> first | rfl | (congr 1 <;> omega)

private theorem clampExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (b : Nat) (bound : b < 2^64) {s91 : Cpu}
    (H91 : At e s91 91 e.cpu.mem) (total : s91.regs.get .rax = addr b)
    (correct : (if divisor m a = 0 then Answer.invalid else .ok (clamp m a b)) = decode (ref m a)) :
    Runs e m a s91 ((e.base+addr 91,i91) :: (e.base+addr 98,i98) :: (e.base+addr 105,i105) ::
      (e.base+addr 108,i108) :: (if divisor m a = 0 then invalidLog e else (e.base+addr 110,i110) :: (e.base+addr 112,i112) :: (e.base+addr 115,i115) ::
      (e.base+addr 118,i118) :: (e.base+addr 125,i125) :: (e.base+addr 128,i128) ::
      (e.base+addr 132,i132) :: (e.base+addr 135,i135) :: successLog e))
      (⟨false,addr (a.node+1024),8⟩ :: ⟨false,addr (a.node+1112),8⟩ :: (if divisor m a = 0 then returnData e else ⟨false,addr (a.node+1104),8⟩ :: exitData e a)) := by
  have dv : (addr (divisor m a)).toNat = divisor m a := word ..
  have bn : (addr b).toNat = b := Nat.mod_eq_of_lt bound
  have dn : (addr (b / divisor m a)).toNat = b / divisor m a :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) bound)
  obtain ⟨s98,eq91⟩ : ∃ b, b = step i91 s91 := ⟨_,rfl⟩
  obtain ⟨H98,set91,keep91⟩ := i91Write H91 eq91
  have ptr91 : s91.regs.get .rsi + addr 1024 = addr (a.node+1024) := by
    rw [nodePtr ha H91,← BitVec.ofNat_add] <;> rfl
  have read91 : s91.mem.readSize .q (s91.regs.get .rsi + addr 1024) = addr (u64At m (a.node+1024)) := by
    rw [ptr91,H91.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+1024) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;have := he.pHeader;omega)
  have obs91 : accessOf i91 s91 = [⟨false,addr (a.node+1024),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i91,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr91
  have val91 : s98.regs.get .r10 = addr (groups m a) := by
    rw [set91,read91]
    <;> rfl
  obtain ⟨s105,eq98⟩ : ∃ b, b = step i98 s98 := ⟨_,rfl⟩
  obtain ⟨H105,set98,keep98⟩ := i98Write H98 eq98
  have ptr98 : s98.regs.get .rsi + addr 1112 = addr (a.node+1112) := by
    rw [nodePtr ha H98,← BitVec.ofNat_add] <;> rfl
  have read98 : s98.mem.readSize .q (s98.regs.get .rsi + addr 1112) = addr (u64At m (a.node+1112)) := by
    rw [ptr98,H98.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+1112) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;have := he.pHeader;omega)
  have obs98 : accessOf i98 s98 = [⟨false,addr (a.node+1112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i98,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr98
  have val98 : s105.regs.get .r9 = addr (divisor m a) := by
    rw [set98,read98]
    <;> rfl
  obtain ⟨s108,eq105⟩ : ∃ b, b = step i105 s105 := ⟨_,rfl⟩
  obtain ⟨H108,set105,regs105⟩ := i105Write H105 eq105
  obtain ⟨s110,eq108⟩ : ∃ b, b = step i108 s108 := ⟨_,rfl⟩
  obtain ⟨H110,regs108⟩ := jump108 ha H108 eq108 (divisor m a = 0) (by
    rw [set105,val98]; apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,← BitVec.toNat_inj,dv];rfl)
  by_cases z : divisor m a = 0
  case pos =>
    rw [ite_eq_left z] at H110 correct
    simp only [ite_eq_left z]
    have tail := invalidExit he ha H110 correct
    have run108 := prepend ha H108 (loaded ha H108) (op := i108) rfl (by change 108 + 2 ≤ 167; decide) eq108 rfl rfl rfl (items := []) rfl tail
    have run105 := prepend ha H105 (loaded ha H105) (op := i105) rfl (by change 105 + 3 ≤ 167; decide) eq105 rfl rfl rfl (items := []) rfl run108
    have run98 := prepend ha H98 (loaded ha H98) (op := i98) rfl (by change 98 + 7 ≤ 167; decide) eq98 rfl rfl rfl obs98 run105
    have run91 := prepend ha H91 (loaded ha H91) (op := i91) rfl (by change 91 + 7 ≤ 167; decide) eq91 rfl rfl rfl obs91 run98
    exact run91

  rw [ite_eq_right z] at H110 correct
  simp only [ite_eq_right z]
  obtain ⟨s112,eq110⟩ : ∃ b, b = step i110 s110 := ⟨_,rfl⟩
  obtain ⟨H112,set110,keep110⟩ := i110Write H110 eq110
  have val110 : s112.regs.get .rdx = 0 := by
    rw [set110]
    <;> rfl
  obtain ⟨s115,eq112⟩ : ∃ b, b = step i112 s112 := ⟨_,rfl⟩
  have nr : s112.regs.get .r9 = addr (divisor m a) := (by rw [keep110 .r9 (by decide),regs108,regs105,val98] <;> rfl)
  have nz : s112.regs.get .r9 ≠ 0#64 := by
    rw [nr,Ne,← BitVec.toNat_inj,dv];exact z
  have div := step_div_r9 s112 H112.live val110 nz
  dsimp only at div
  rw [← eq112] at div
  obtain ⟨live,mem,pc,df,fp,quot,keep112⟩ := div
  have H115 := H112.same (len := 3) live pc mem (fun g ha _ hd _ _ _ => keep112 g ha hd) df fp
  have val112 : s115.regs.get .rax = addr (b / divisor m a) := by
    rw [quot,nr,dv,keep110 .rax (by decide),regs108,regs105,keep98 .rax (by decide),keep91 .rax (by decide),total,bn]
  obtain ⟨s118,eq115⟩ : ∃ b, b = step i115 s115 := ⟨_,rfl⟩
  obtain ⟨H118,set115,keep115⟩ := i115Write H115 eq115
  have val115 : s118.regs.get .r11 = addr (b / divisor m a) := by
    rw [set115]
    rw [val112]
    <;> rfl
  obtain ⟨s125,eq118⟩ : ∃ b, b = step i118 s118 := ⟨_,rfl⟩
  obtain ⟨H125,set118,keep118⟩ := i118Write H118 eq118
  have ptr118 : s118.regs.get .rsi + addr 1104 = addr (a.node+1104) := by
    rw [nodePtr ha H118,← BitVec.ofNat_add] <;> rfl
  have read118 : s118.mem.readSize .q (s118.regs.get .rsi + addr 1104) = addr (u64At m (a.node+1104)) := by
    rw [ptr118,H118.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+1104) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;have := he.pHeader;omega)
  have obs118 : accessOf i118 s118 = [⟨false,addr (a.node+1104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i118,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr118
  have val118 : s125.regs.get .r9 = addr (least m a) := by
    rw [set118,read118]
    <;> rfl
  obtain ⟨s128,eq125⟩ : ∃ b, b = step i125 s125 := ⟨_,rfl⟩
  obtain ⟨H128,set125,regs125⟩ := i125Write H125 eq125
  have lm : (addr (least m a)).toNat = least m a := word ..
  have gm : (addr (groups m a)).toNat = groups m a := word ..
  have mm : (addr (max (b / divisor m a) (least m a))).toNat = max (b / divisor m a) (least m a) := by
    rw [Nat.max_def];split <;> assumption
  obtain ⟨s132,eq128⟩ : ∃ b, b = step i128 s128 := ⟨_,rfl⟩
  obtain ⟨H132,set128,keep128⟩ := i128Write H128 eq128
  have val128 : s132.regs.get .r11 = addr (max (b / divisor m a) (least m a)) := by
    rw [set128]
    rw [set125,regs125,keep118 .r11 (by decide),val115,val118,dn,lm]
    exact maxVal ..
  obtain ⟨s135,eq132⟩ : ∃ b, b = step i132 s132 := ⟨_,rfl⟩
  obtain ⟨H135,set132,regs132⟩ := i132Write H132 eq132
  obtain ⟨s139,eq135⟩ : ∃ b, b = step i135 s135 := ⟨_,rfl⟩
  obtain ⟨H139,set135,keep135⟩ := i135Write H135 eq135
  have val135 : s139.regs.get .r11 = addr (clamp m a b) := by
    rw [set135]
    rw [set132,regs132,keep128 .r10 (by decide),regs125,keep118 .r10 (by decide),keep115 .r10 (by decide),keep112 .r10 (by decide) (by decide),keep110 .r10 (by decide),regs108,regs105,keep98 .r10 (by decide),val91,val128,mm,gm]
    simp only [decide_eq_true_eq,clamp,Nat.min_def,← Nat.not_le,ite_not]
    split
    <;> rfl
  have run135 := prepend ha H135 (loaded ha H135) (op := i135) rfl (by change 135 + 4 ≤ 167; decide) eq135 rfl rfl rfl (items := []) rfl (successExit he ha H139 _ (clampBound ..) val135 correct)
  have run132 := prepend ha H132 (loaded ha H132) (op := i132) rfl (by change 132 + 3 ≤ 167; decide) eq132 rfl rfl rfl (items := []) rfl run135
  have run128 := prepend ha H128 (loaded ha H128) (op := i128) rfl (by change 128 + 4 ≤ 167; decide) eq128 rfl rfl rfl (items := []) rfl run132
  have run125 := prepend ha H125 (loaded ha H125) (op := i125) rfl (by change 125 + 3 ≤ 167; decide) eq125 rfl rfl rfl (items := []) rfl run128
  have run118 := prepend ha H118 (loaded ha H118) (op := i118) rfl (by change 118 + 7 ≤ 167; decide) eq118 rfl rfl rfl obs118 run125
  have run115 := prepend ha H115 (loaded ha H115) (op := i115) rfl (by change 115 + 3 ≤ 167; decide) eq115 rfl rfl rfl (items := []) rfl run118
  have run112 := prepend ha H112 (loaded ha H112) (op := i112) rfl (by change 112 + 3 ≤ 167; decide) eq112 rfl rfl rfl (items := []) rfl run115
  have run110 := prepend ha H110 (loaded ha H110) (op := i110) rfl (by change 110 + 2 ≤ 167; decide) eq110 rfl rfl rfl (items := []) rfl run112
  have run108 := prepend ha H108 (loaded ha H108) (op := i108) rfl (by change 108 + 2 ≤ 167; decide) eq108 rfl rfl rfl (items := []) rfl run110
  have run105 := prepend ha H105 (loaded ha H105) (op := i105) rfl (by change 105 + 3 ≤ 167; decide) eq105 rfl rfl rfl (items := []) rfl run108
  have run98 := prepend ha H98 (loaded ha H98) (op := i98) rfl (by change 98 + 7 ≤ 167; decide) eq98 rfl rfl rfl obs98 run105
  have run91 := prepend ha H91 (loaded ha H91) (op := i91) rfl (by change 91 + 7 ≤ 167; decide) eq91 rfl rfl rfl obs91 run98
  exact run91


def bit (l : Bool) : Val := if l then 1 else 0

private theorem finishScan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (b : Nat) (l : Bool) (bound : b < 2^64)
    {s86 : Cpu} (H86 : At e s86 86 e.cpu.mem)
    (total : s86.regs.get .rax = addr b) (flag : s86.regs.get .r11 = bit l)
    (correct : finish m a b l = decode (ref m a)) :
    Runs e m a s86 (pathEnd e m a l) (itemsEnd e m a l) := by
  obtain ⟨s89,eq86⟩ : ∃ b, b = step i86 s86 := ⟨_,rfl⟩
  obtain ⟨H89,set86,regs86⟩ := i86Write H86 eq86
  obtain ⟨s91,eq89⟩ : ∃ b, b = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H91,regs89⟩ := jump89 ha H89 eq89 (l = false) (by
    rw [set86,flag];cases l <;> decide)
  unfold pathEnd itemsEnd
  cases l <;> simp only [finish,Bool.false_eq_true,ite_false,ite_true] at correct ⊢
  · have tail := emptyExit he ha H91 correct
    have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by change 89 + 2 ≤ 167; decide) eq89 rfl rfl rfl (items := []) rfl tail
    have run86 := prepend ha H86 (loaded ha H86) (op := i86) rfl (by change 86 + 3 ≤ 167; decide) eq86 rfl rfl rfl (items := []) rfl run89
    exact run86

  · have tail := clampExit he ha b bound H91 (by rw [regs89,regs86,total] <;> rfl) correct
    have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by change 89 + 2 ≤ 167; decide) eq89 rfl rfl rfl (items := []) rfl tail
    have run86 := prepend ha H86 (loaded ha H86) (op := i86) rfl (by change 86 + 3 ≤ 167; decide) eq86 rfl rfl rfl (items := []) rfl run89
    exact run86


private def Chain (e : Env) (m : Memory) (a : Args) (i n b : Nat) (l : Bool) :=
  ∀ s, At e s 25 e.cpu.mem → s.regs.get .r8 = addr (u64At m a.epoch) →
    s.regs.get .r9 = addr (proposer a i) → s.regs.get .r10 = addr n →
    s.regs.get .rax = addr b → s.regs.get .r11 = bit l →
    scan m a i n b l = decode (ref m a) →
    Runs e m a s (path e m a i n b l) (items e m a i n b l)

private theorem advance {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a) (i n b : Nat) (l : Bool)
    (next : Chain e m a (i+1) n b l)
    {s74 : Cpu} (H74 : At e s74 74 e.cpu.mem)
    (epoch : s74.regs.get .r8 = addr (u64At m a.epoch)) (prop : s74.regs.get .r9 = addr (proposer a i))
    (left : s74.regs.get .r10 = addr (n+1)) (total : s74.regs.get .rax = addr b)
    (flag : s74.regs.get .r11 = bit l)
    (correct : scan m a (i+1) n b l = decode (ref m a)) : Runs e m a s74 ((pathAdvance e (path e m a (i+1) n (b) l))) ((itemsAdvance e (items e m a (i+1) n (b) l))) := by
  obtain ⟨s81,eq74⟩ : ∃ b, b = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H81,set74,keep74⟩ := i74Write H74 eq74
  have val74 : s81.regs.get .r9 = addr (proposer a (i+1)) := by
    rw [set74,prop]
    rw [show proposer a (i+1) = proposer a i + 136 by unfold proposer;omega,addr,addr,BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s84,eq81⟩ : ∃ b, b = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H84,set81,keep81⟩ := i81Write H81 eq81
  have val81 : s84.regs.get .r10 = addr n := by
    rw [set81,keep74 .r10 (by decide),left]
    rw [addr,BitVec.ofNat_add]
    change addr n + 1#64 - 1#64 = addr n
    bv_omega
  obtain ⟨s86,eq84⟩ : ∃ b, b = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H25,regs84⟩ := jump84 ha H84 eq84
  have tail := next _ H25
      (by rw [regs84,keep81 .r8 (by decide),keep74 .r8 (by decide),epoch] <;> rfl)
      (by rw [regs84,keep81 .r9 (by decide),val74] <;> rfl)
      (by rw [regs84,val81] <;> rfl)
      (by rw [regs84,keep81 .rax (by decide),keep74 .rax (by decide),total] <;> rfl)
      (by rw [regs84,keep81 .r11 (by decide),keep74 .r11 (by decide),flag] <;> rfl) correct
  have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by change 84 + 2 ≤ 167; decide) eq84 rfl rfl rfl (items := []) rfl tail
  have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by change 81 + 3 ≤ 167; decide) eq81 rfl rfl rfl (items := []) rfl run84
  have run74 := prepend ha H74 (loaded ha H74) (op := i74) rfl (by change 74 + 7 ≤ 167; decide) eq74 rfl rfl rfl (items := []) rfl run81
  exact run74


private theorem includeBalance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n b : Nat)
    (bound : b < 2^64) (next : ∀ v, v < 2^64 → ∀ l, Chain e m a (i+1) n v l)
    {s54 : Cpu} (H54 : At e s54 54 e.cpu.mem)
    (epoch : s54.regs.get .r8 = addr (u64At m a.epoch)) (prop : s54.regs.get .r9 = addr (proposer a i))
    (left : s54.regs.get .r10 = addr (n+1)) (total : s54.regs.get .rax = addr b)
    (flag : s54.regs.get .r11 = bit true)
    (idx : s54.regs.get .rdx = addr (index m a i)) (inside : index m a i < a.size)
    (correct : (if b+balance m a (index m a i) < 2^64 then scan m a (i+1) n (b+balance m a (index m a i)) true else Answer.overflow) = decode (ref m a)) :
    Runs e m a s54 ((e.base+addr 54,i54) :: (e.base+addr 58,(i58 a.preset)) :: (e.base+addr 65,i65) ::
      (e.base+addr 68,i68) :: (e.base+addr 72,i72) :: (if b+balance m a (index m a i) < 2^64 then (pathAdvance e (path e m a (i+1) n (b+balance m a (index m a i)) true)) else overflowLog e)) (⟨false,addr (a.state+validatorsOffset a.preset),8⟩ :: ⟨false,addr (row a (index m a i)+80),8⟩ :: (if b+balance m a (index m a i) < 2^64 then (itemsAdvance e (items e m a (i+1) n (b+balance m a (index m a i)) true)) else returnData e)) := by
  obtain ⟨s58,eq54⟩ : ∃ b, b = step i54 s54 := ⟨_,rfl⟩
  have h := i54Step H54.live
  dsimp only at h
  rw [← eq54] at h
  obtain ⟨live,pc,mem,keep54,df,fp,set54⟩ := h
  have H58 := H54.same (len := 4) live pc mem (fun g _ _ hd _ _ _ => keep54 g hd) df fp
  have val54 : s58.regs.get .rdx = addr (index m a i*128) := by
    rw [set54,idx,BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul ..).symm
  obtain ⟨s65,eq58⟩ : ∃ b, b = step (i58 a.preset) s58 := ⟨_,rfl⟩
  obtain ⟨H65,set58,keep58⟩ := i58Write a.preset H58 eq58
  have ptr58 : s58.regs.get .rdi + addr (validatorsOffset a.preset) = addr (a.state+validatorsOffset a.preset) := by
    rw [statePtr ha H58,← BitVec.ofNat_add] <;> rfl
  have read58 : s58.mem.readSize .q (s58.regs.get .rdi + addr (validatorsOffset a.preset)) = addr (u64At m (a.state+validatorsOffset a.preset)) := by
    rw [ptr58,H58.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.state+validatorsOffset a.preset) 8 by
      have hf := he.stateFit;unfold Fits at hf ⊢;have := he.vRoom;have := he.vHeader;omega)
  have obs58 : accessOf (i58 a.preset) s58 = [⟨false,addr (a.state+validatorsOffset a.preset),8⟩] := by
    cases hp : a.preset <;>
      simp [accessOf,dataAccesses,operandAccess,i58,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl] <;>
      simpa [addr,hp,validatorsOffset,GetTotalBalance.validatorsOffset] using ptr58
  have val58 : s65.regs.get .rdx = addr (index m a i*128+a.validators) := by
    rw [set58,read58,val54]
    rw [he.vOffset,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s68,eq65⟩ : ∃ b, b = step i65 s65 := ⟨_,rfl⟩
  obtain ⟨H68,set65,keep65⟩ := i65Write H65 eq65
  have val65 : s68.regs.get .rdx = addr (row a (index m a i)) := by
    rw [set65,val58]
    rw [statePtr ha H65,← BitVec.ofNat_add,row,show index m a i*128+a.validators+a.state =
      a.state+a.validators+index m a i*128 by omega]
    <;> rfl
  obtain ⟨s72,eq68⟩ : ∃ b, b = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H72,carry68,set68,keep68⟩ := i68Write H68 eq68
  have ptr68 : s68.regs.get .rdx + addr 80 = addr (row a (index m a i)+80) := by
    rw [val65,← BitVec.ofNat_add] <;> rfl
  have read68 : s68.mem.readSize .q (s68.regs.get .rdx + addr 80) = addr (u64At m (row a (index m a i)+80)) := by
    rw [ptr68,H68.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (index m a i)+80) 8 by
      have hf := he.stateFit;unfold Fits at hf ⊢;have := he.vRoom;unfold row;omega)
  have obs68 : accessOf i68 s68 = [⟨false,addr (row a (index m a i)+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr68
  have val68 : s72.regs.get .rax = addr (b+balance m a (index m a i)) := by
    rw [set68,read68,keep65 .rax (by decide),keep58 .rax (by decide),keep54 .rax (by decide),total]
    rw [← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s74,eq72⟩ : ∃ b, b = step i72 s72 := ⟨_,rfl⟩
  obtain ⟨H74,regs72⟩ := jump72 ha H72 eq72 (¬ (b+balance m a (index m a i) < 2^64)) (by
    rw [carry68,read68,keep65 .rax (by decide),keep58 .rax (by decide),keep54 .rax (by decide),total,word,show (addr b).toNat = b from Nat.mod_eq_of_lt bound]
    simp only [Nat.not_lt,balance])
  by_cases fit : b+balance m a (index m a i) < 2^64
  case neg =>
    rw [ite_eq_left fit] at H74
    rw [ite_eq_right fit] at correct
    simp only [ite_eq_right fit]
    have tail := overflowExit he ha H74 correct
    have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 2 ≤ 167; decide) eq72 rfl rfl rfl (items := []) rfl tail
    have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by change 68 + 4 ≤ 167; decide) eq68 rfl rfl rfl obs68 run72
    have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 3 ≤ 167; decide) eq65 rfl rfl rfl (items := []) rfl run68
    have run58 := prepend ha H58 (loaded ha H58) (op := (i58 a.preset)) rfl (by change 58 + 7 ≤ 167; decide) eq58 rfl rfl rfl obs58 run65
    have run54 := prepend ha H54 (loaded ha H54) (op := i54) rfl (by change 54 + 4 ≤ 167; decide) eq54 rfl rfl rfl (items := []) rfl run58
    exact run54

  rw [ite_eq_right (fun h => h fit)] at H74
  rw [ite_eq_left fit] at correct
  simp only [ite_eq_left fit]
  have tail := advance he ha i n _ true (next _ fit true) H74
      (by rw [regs72,keep68 .r8 (by decide),keep65 .r8 (by decide),keep58 .r8 (by decide),keep54 .r8 (by decide),epoch] <;> rfl)
      (by rw [regs72,keep68 .r9 (by decide),keep65 .r9 (by decide),keep58 .r9 (by decide),keep54 .r9 (by decide),prop] <;> rfl)
      (by rw [regs72,keep68 .r10 (by decide),keep65 .r10 (by decide),keep58 .r10 (by decide),keep54 .r10 (by decide),left] <;> rfl)
      (by rw [regs72,val68] <;> rfl)
      (by rw [regs72,keep68 .r11 (by decide),keep65 .r11 (by decide),keep58 .r11 (by decide),keep54 .r11 (by decide),flag] <;> rfl) correct
  have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 2 ≤ 167; decide) eq72 rfl rfl rfl (items := []) rfl tail
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by change 68 + 4 ≤ 167; decide) eq68 rfl rfl rfl obs68 run72
  have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 3 ≤ 167; decide) eq65 rfl rfl rfl (items := []) rfl run68
  have run58 := prepend ha H58 (loaded ha H58) (op := (i58 a.preset)) rfl (by change 58 + 7 ≤ 167; decide) eq58 rfl rfl rfl obs58 run65
  have run54 := prepend ha H54 (loaded ha H54) (op := i54) rfl (by change 54 + 4 ≤ 167; decide) eq54 rfl rfl rfl (items := []) rfl run58
  exact run54


private theorem inspect {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n b : Nat) (l : Bool)
    (bound : b < 2^64) (next : ∀ v, v < 2^64 → ∀ l, Chain e m a (i+1) n v l)
    {s30 : Cpu} (H30 : At e s30 30 e.cpu.mem)
    (epoch : s30.regs.get .r8 = addr (u64At m a.epoch)) (prop : s30.regs.get .r9 = addr (proposer a i))
    (left : s30.regs.get .r10 = addr (n+1)) (total : s30.regs.get .rax = addr b)
    (flag : s30.regs.get .r11 = bit l)
    (lt : i < a.count) (correct : scan m a i (n+1) b l = decode (ref m a)) :
    Runs e m a s30 (pathBody e m a i b (pathAdvance e (path e m a (i+1) n (b) l)) (pathAdvance e (path e m a (i+1) n (b) true)) (pathAdvance e (path e m a (i+1) n (b+balance m a (index m a i)) true))) (itemsBody e m a i b (itemsAdvance e (items e m a (i+1) n (b) l)) (itemsAdvance e (items e m a (i+1) n (b) true)) (itemsAdvance e (items e m a (i+1) n (b+balance m a (index m a i)) true))) := by
  rw [more m a i n b l bound] at correct
  unfold pathBody itemsBody
  obtain ⟨s34,eq30⟩ : ∃ b, b = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H34,set30,regs30⟩ := i30Write H30 eq30
  have ptr30 : s30.regs.get .r9 + addr 8 = addr (proposer a i+8) := by
    rw [prop,← BitVec.ofNat_add] <;> rfl
  have read30 : s30.mem.readSize .q (s30.regs.get .r9 + addr 8) = addr (u64At m (proposer a i+8)) := by
    rw [ptr30,H30.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (proposer a i+8) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;unfold proposer;omega)
  have obs30 : accessOf i30 s30 = [⟨false,addr (proposer a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr30
  obtain ⟨s36,eq34⟩ : ∃ b, b = step i34 s34 := ⟨_,rfl⟩
  obtain ⟨H36,regs34⟩ := jump34 ha H34 eq34 (¬ active m a i) (by
    rw [set30,read30,epoch,word,word];simp only [active,Nat.not_lt])
  by_cases act : active m a i
  case neg =>
    rw [ite_eq_left act] at H36
    simp only [ite_eq_right act] at correct ⊢
    have tail := advance he ha i n b l (next b bound l) H36
        (by rw [regs34,regs30,epoch] <;> rfl)
        (by rw [regs34,regs30,prop] <;> rfl)
        (by rw [regs34,regs30,left] <;> rfl)
        (by rw [regs34,regs30,total] <;> rfl)
        (by rw [regs34,regs30,flag] <;> rfl) correct
    have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 2 ≤ 167; decide) eq34 rfl rfl rfl (items := []) rfl tail
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 4 ≤ 167; decide) eq30 rfl rfl rfl obs30 run34
    exact run30

  rw [ite_eq_right (fun h => h act)] at H36
  simp only [ite_eq_left act] at correct ⊢
  obtain ⟨s42,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H42,set36,keep36⟩ := i36Write H36 eq36
  have val36 : s42.regs.get .r11 = 1 := by
    rw [set36]
    <;> rfl
  obtain ⟨s45,eq42⟩ : ∃ b, b = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H45,set42,keep42⟩ := i42Write H42 eq42
  have ptr42 : s42.regs.get .r9 + addr 0 = addr (proposer a i+0) := by
    rw [keep36 .r9 (by decide),regs34,regs30,prop,← BitVec.ofNat_add] <;> rfl
  have read42 : s42.mem.readSize .q (s42.regs.get .r9 + addr 0) = addr (u64At m (proposer a i+0)) := by
    rw [ptr42,H42.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (proposer a i+0) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;unfold proposer;omega)
  have obs42 : accessOf i42 s42 = [⟨false,addr (proposer a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i42,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr42
  have val42 : s45.regs.get .rdx = addr (index m a i) := by
    rw [set42,read42]
    <;> rfl
  obtain ⟨s52,eq45⟩ : ∃ b, b = step (i45 a.preset) s45 := ⟨_,rfl⟩
  obtain ⟨H52,set45,regs45⟩ := i45Write a.preset H45 eq45
  have ptr45 : s45.regs.get .rdi + addr (validatorsOffset a.preset+8) = addr (a.state+(validatorsOffset a.preset+8)) := by
    rw [statePtr ha H45,← BitVec.ofNat_add] <;> rfl
  have read45 : s45.mem.readSize .q (s45.regs.get .rdi + addr (validatorsOffset a.preset+8)) = addr (u64At m (a.state+(validatorsOffset a.preset+8))) := by
    rw [ptr45,H45.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.state+(validatorsOffset a.preset+8)) 8 by
      have hf := he.stateFit;unfold Fits at hf ⊢;have := he.vRoom;have := he.vHeader;omega)
  have obs45 : accessOf (i45 a.preset) s45 = [⟨false,addr (a.state+(validatorsOffset a.preset+8)),8⟩] := by
    cases hp : a.preset <;>
      simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl] <;>
      simpa [addr,hp,validatorsOffset,GetTotalBalance.validatorsOffset] using ptr45
  obtain ⟨s54,eq52⟩ : ∃ b, b = step i52 s52 := ⟨_,rfl⟩
  obtain ⟨H54,regs52⟩ := jump52 ha H52 eq52 (¬ index m a i < a.size) (by
    rw [set45,read45,val42,word,he.vSize];simp only [index,word,Nat.not_lt])
  by_cases inside : index m a i < a.size
  case neg =>
    rw [ite_eq_left inside] at H54
    simp only [ite_eq_right inside] at correct ⊢
    have tail := advance he ha i n b true (next b bound true) H54
        (by rw [regs52,regs45,keep42 .r8 (by decide),keep36 .r8 (by decide),regs34,regs30,epoch] <;> rfl)
        (by rw [regs52,regs45,keep42 .r9 (by decide),keep36 .r9 (by decide),regs34,regs30,prop] <;> rfl)
        (by rw [regs52,regs45,keep42 .r10 (by decide),keep36 .r10 (by decide),regs34,regs30,left] <;> rfl)
        (by rw [regs52,regs45,keep42 .rax (by decide),keep36 .rax (by decide),regs34,regs30,total] <;> rfl)
        (by rw [regs52,regs45,keep42 .r11 (by decide),val36] <;> rfl) correct
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 2 ≤ 167; decide) eq52 rfl rfl rfl (items := []) rfl tail
    have run45 := prepend ha H45 (loaded ha H45) (op := (i45 a.preset)) rfl (by change 45 + 7 ≤ 167; decide) eq45 rfl rfl rfl obs45 run52
    have run42 := prepend ha H42 (loaded ha H42) (op := i42) rfl (by change 42 + 3 ≤ 167; decide) eq42 rfl rfl rfl obs42 run45
    have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 6 ≤ 167; decide) eq36 rfl rfl rfl (items := []) rfl run42
    have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 2 ≤ 167; decide) eq34 rfl rfl rfl (items := []) rfl run36
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 4 ≤ 167; decide) eq30 rfl rfl rfl obs30 run34
    exact run30

  rw [ite_eq_right (fun h => h inside)] at H54
  simp only [ite_eq_left inside] at correct ⊢
  have tail := includeBalance he ha i n b bound next H54
      (by rw [regs52,regs45,keep42 .r8 (by decide),keep36 .r8 (by decide),regs34,regs30,epoch] <;> rfl)
      (by rw [regs52,regs45,keep42 .r9 (by decide),keep36 .r9 (by decide),regs34,regs30,prop] <;> rfl)
      (by rw [regs52,regs45,keep42 .r10 (by decide),keep36 .r10 (by decide),regs34,regs30,left] <;> rfl)
      (by rw [regs52,regs45,keep42 .rax (by decide),keep36 .rax (by decide),regs34,regs30,total] <;> rfl)
      (by rw [regs52,regs45,keep42 .r11 (by decide),val36] <;> rfl)
      (by rw [regs52,regs45,val42] <;> rfl) inside correct
  have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 2 ≤ 167; decide) eq52 rfl rfl rfl (items := []) rfl tail
  have run45 := prepend ha H45 (loaded ha H45) (op := (i45 a.preset)) rfl (by change 45 + 7 ≤ 167; decide) eq45 rfl rfl rfl obs45 run52
  have run42 := prepend ha H42 (loaded ha H42) (op := i42) rfl (by change 42 + 3 ≤ 167; decide) eq42 rfl rfl rfl obs42 run45
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 6 ≤ 167; decide) eq36 rfl rfl rfl (items := []) rfl run42
  have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 2 ≤ 167; decide) eq34 rfl rfl rfl (items := []) rfl run36
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 4 ≤ 167; decide) eq30 rfl rfl rfl obs30 run34
  exact run30


private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n b : Nat) (l : Bool)
    (fit : i+n ≤ a.count) (bound : b < 2^64) : Chain e m a i n b l := by
  induction n generalizing i b l with
  | zero =>
    intro s25 H25 epoch prop left total flag correct
    rw [empty _ _ _ _ _ bound] at correct
    rw [path,items]
    obtain ⟨s28,eq25⟩ : ∃ b, b = step i25 s25 := ⟨_,rfl⟩
    obtain ⟨H28,set25,regs25⟩ := i25Write H25 eq25
    obtain ⟨s30,eq28⟩ : ∃ b, b = step i28 s28 := ⟨_,rfl⟩
    obtain ⟨H30,regs28⟩ := jump28 ha H28 eq28 (True) (by
      rw [set25,left];decide)
    have tail := finishScan he ha b l bound H30 (by rw [regs28,regs25,total] <;> rfl) (by rw [regs28,regs25,flag] <;> rfl) correct
    have run28 := prepend ha H28 (loaded ha H28) (op := i28) rfl (by change 28 + 2 ≤ 167; decide) eq28 rfl rfl rfl (items := []) rfl tail
    have run25 := prepend ha H25 (loaded ha H25) (op := i25) rfl (by change 25 + 3 ≤ 167; decide) eq25 rfl rfl rfl (items := []) rfl run28
    exact run25

  | succ n ih =>
    intro s25 H25 epoch prop left total flag correct
    have small : n+1 < 2^64 := by have := countBound he;omega
    rw [path,items]
    obtain ⟨s28,eq25⟩ : ∃ b, b = step i25 s25 := ⟨_,rfl⟩
    obtain ⟨H28,set25,regs25⟩ := i25Write H25 eq25
    obtain ⟨s30,eq28⟩ : ∃ b, b = step i28 s28 := ⟨_,rfl⟩
    obtain ⟨H30,regs28⟩ := jump28 ha H28 eq28 (False) (by
      rw [set25,left]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,← BitVec.toNat_inj,show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt small]
      change (n+1=0) ↔ False
      simp)
    have tail := inspect he ha i n b l bound (fun v h l => ih (i+1) v l (by omega) h) H30
        (by rw [regs28,regs25,epoch] <;> rfl)
        (by rw [regs28,regs25,prop] <;> rfl)
        (by rw [regs28,regs25,left] <;> rfl)
        (by rw [regs28,regs25,total] <;> rfl)
        (by rw [regs28,regs25,flag] <;> rfl) (by omega) correct
    have run28 := prepend ha H28 (loaded ha H28) (op := i28) rfl (by change 28 + 2 ≤ 167; decide) eq28 rfl rfl rfl (items := []) rfl tail
    have run25 := prepend ha H25 (loaded ha H25) (op := i25) rfl (by change 25 + 3 ≤ 167; decide) eq25 rfl rfl rfl (items := []) rfl run28
    exact run25

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have ep : s0.regs.get .rdx = addr a.epoch := ha.2.argValues 2 (by simp [argsList])
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have ptr0 : s0.regs.get .rdx + addr 0 = addr (a.epoch) := by
    rw [ep,← BitVec.ofNat_add] <;> rfl
  have read0 : s0.mem.readSize .q (s0.regs.get .rdx + addr 0) = addr (u64At m (a.epoch)) := by
    rw [ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.epoch) 8 by
      have hf := he.epochFit;unfold Fits at hf ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.epoch),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr0
  have val0 : s3.regs.get .r8 = addr (u64At m (a.epoch)) := by
    rw [set0,read0]
    <;> rfl
  obtain ⟨s10,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H10,set3,keep3⟩ := i3Write H3 eq3
  have ptr3 : s3.regs.get .rsi + addr 4240 = addr (a.node+4240) := by
    rw [nodePtr ha H3,← BitVec.ofNat_add] <;> rfl
  have read3 : s3.mem.readSize .q (s3.regs.get .rsi + addr 4240) = addr (u64At m (a.node+4240)) := by
    rw [ptr3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+4240) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;have := he.pHeader;omega)
  have obs3 : accessOf i3 s3 = [⟨false,addr (a.node+4240),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr3
  have val3 : s10.regs.get .r9 = addr a.proposers := by
    rw [set3,read3]
    rw [he.pOffset]
    <;> rfl
  obtain ⟨s13,eq10⟩ : ∃ b, b = step i10 s10 := ⟨_,rfl⟩
  obtain ⟨H13,set10,keep10⟩ := i10Write H10 eq10
  have val10 : s13.regs.get .r9 = addr (proposer a 0) := by
    rw [set10,val3]
    rw [nodePtr ha H10,BitVec.add_comm,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s20,eq13⟩ : ∃ b, b = step i13 s13 := ⟨_,rfl⟩
  obtain ⟨H20,set13,keep13⟩ := i13Write H13 eq13
  have ptr13 : s13.regs.get .rsi + addr 4248 = addr (a.node+4248) := by
    rw [nodePtr ha H13,← BitVec.ofNat_add] <;> rfl
  have read13 : s13.mem.readSize .q (s13.regs.get .rsi + addr 4248) = addr (u64At m (a.node+4248)) := by
    rw [ptr13,H13.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+4248) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;have := he.pRoom;have := he.pHeader;omega)
  have obs13 : accessOf i13 s13 = [⟨false,addr (a.node+4248),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr13
  have val13 : s20.regs.get .r10 = addr a.count := by
    rw [set13,read13]
    rw [he.pCount]
    <;> rfl
  obtain ⟨s22,eq20⟩ : ∃ b, b = step zeroStatus s20 := ⟨_,rfl⟩
  obtain ⟨H22,set20,keep20⟩ := i20Write H20 eq20
  have val20 : s22.regs.get .rax = 0 := by
    rw [set20]
    <;> rfl
  obtain ⟨s25,eq22⟩ : ∃ b, b = step i22 s22 := ⟨_,rfl⟩
  obtain ⟨H25,set22,keep22⟩ := i22Write H22 eq22
  have val22 : s25.regs.get .r11 = 0 := by
    rw [set22]
    <;> rfl
  have tail := loop he ha 0 a.count 0 false (by omega) (by decide) _ H25
      (by rw [keep22 .r8 (by decide),keep20 .r8 (by decide),keep13 .r8 (by decide),keep10 .r8 (by decide),keep3 .r8 (by decide),val0] <;> rfl)
      (by rw [keep22 .r9 (by decide),keep20 .r9 (by decide),keep13 .r9 (by decide),val10] <;> rfl)
      (by rw [keep22 .r10 (by decide),keep20 .r10 (by decide),val13] <;> rfl)
      (by rw [keep22 .rax (by decide),val20] <;> rfl)
      (by rw [val22] <;> rfl) (ref_eq m a).symm
  have run22 := prepend ha H22 (loaded ha H22) (op := i22) rfl (by change 22 + 3 ≤ 167; decide) eq22 rfl rfl rfl (items := []) rfl tail
  have run20 := prepend ha H20 (loaded ha H20) (op := zeroStatus) rfl (by change 20 + 2 ≤ 167; decide) eq20 rfl rfl rfl (items := []) rfl run22
  have run13 := prepend ha H13 (loaded ha H13) (op := i13) rfl (by change 13 + 7 ≤ 167; decide) eq13 rfl rfl rfl obs13 run20
  have run10 := prepend ha H10 (loaded ha H10) (op := i10) rfl (by change 10 + 3 ≤ 167; decide) eq10 rfl rfl rfl (items := []) rfl run13
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 7 ≤ 167; decide) eq3 rfl rfl rfl obs3 run10
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 167; decide) eq0 rfl rfl rfl obs0 run3
  exact run0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ a.stateBytes ∧ x = ⟨false,addr (a.state+j),8⟩) ∨
      (∃ j, j+8 ≤ a.nodeBytes ∧ x = ⟨false,addr (a.node+j),8⟩) ∨
      x = ⟨false,addr a.epoch,8⟩

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    exact (List.mem_cons.mp hx).elim (fun h => Or.inr (Or.inl h)) ret
  have node (d : Nat) (hd : d+8 ≤ a.nodeBytes) (hx : x = ⟨false,addr (a.node+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩)))
  have state (d : Nat) (hd : d+8 ≤ a.stateBytes) (hx : x = ⟨false,addr (a.state+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))
  have := he.pRoom
  have := he.vRoom
  have := he.pHeader
  have := he.vHeader
  have scan (n i b : Nat) (l : Bool) (fit : i+n ≤ a.count)
      (hx : x ∈ items e m a i n b l) : okAccess e a x := by
    induction n generalizing i b l with
    | zero =>
      rw [items,itemsEnd] at hx
      split at hx
      case isFalse => exact exit hx
      obtain hx | hx := List.mem_cons.mp hx
      · exact node _ (by omega) hx
      obtain hx | hx := List.mem_cons.mp hx
      · exact node _ (by omega) hx
      split at hx
      · exact ret hx
      exact (List.mem_cons.mp hx).elim (node 1104 (by omega)) exit
    | succ n ih =>
      rw [items,itemsBody] at hx
      obtain hx | hx := List.mem_cons.mp hx
      · simp only [proposer,Nat.add_assoc] at hx
        exact node _ (by omega) hx
      split at hx
      case isFalse => exact ih _ _ _ (by omega) hx
      obtain hx | hx := List.mem_cons.mp hx
      · simp only [proposer,Nat.add_assoc] at hx
        exact node _ (by omega) hx
      obtain hx | hx := List.mem_cons.mp hx
      · exact state _ (by omega) hx
      split at hx
      case isFalse => exact ih _ _ _ (by omega) hx
      obtain hx | hx := List.mem_cons.mp hx
      · exact state _ (by omega) hx
      obtain hx | hx := List.mem_cons.mp hx
      · simp only [row,Nat.add_assoc] at hx
        exact state _ (by omega) hx
      split at hx
      · exact ih _ _ _ (by omega) hx
      · exact ret hx
  simp only [accesses,List.mem_cons] at h
  rcases h with p | p | p | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr p)))
  · exact node _ (by omega) p
  · exact node _ (by omega) p
  exact scan _ _ _ _ (by omega) h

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


  rcases allowed e m a he x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.stateFit (by omega : d+j < a.stateBytes))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.nodeFit (by omega : d+j < a.nodeBytes)))

  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (within_of_add he.epochFit (List.mem_range.mp hj)))

private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i b : Nat) (l : Bool) :
    (path e m a i n b l).length ≤ 17*n+20 := by
  induction n generalizing i b l with
  | zero =>
    rw [path,pathEnd]
    split
    · split <;> simp only [successLog,invalidLog,List.length_cons,List.length_nil] <;> decide
    · simp only [emptyLog,List.length_cons,List.length_nil];decide
  | succ n ih =>
    have skip := ih (i+1) b l
    have live := ih (i+1) b true
    have inc := ih (i+1) (b+balance m a (index m a i)) true
    rw [path,pathBody]
    split
    case isFalse => simp only [pathAdvance,List.length_cons];omega
    split
    case isFalse => simp only [pathAdvance,List.length_cons];omega
    split <;> simp only [pathAdvance,overflowLog,List.length_cons,List.length_nil] <;> omega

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
  · have h := pathSize e m a a.count 0 0 false
    simp only [trace,stepBound,List.length_cons]
    omega
  · simp only [trace, List.cons_append, List.map_cons, observe, ne_eq, List.cons_ne_nil, not_false_eq_true]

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
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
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
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have hv (d : Nat) (hd : d+8 ≤ a.stateBytes) :
      u64At m₁ (a.state+d) = u64At m₂ (a.state+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.state+d+j) = addr (a.state+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.stateFit (by omega : d+j < a.stateBytes))
  have hn (d : Nat) (hd : d+8 ≤ a.nodeBytes) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.nodeFit (by omega : d+j < a.nodeBytes)))
  have hepoch (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.epoch+d) = u64At m₂ (a.epoch+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+d+j) = addr (a.epoch+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.epochFit (by omega : d+j < 8)))
  have := he.pHeader
  have := he.pRoom
  have := he.vRoom
  have heq := hepoch 0 (by decide)
  rw [Nat.add_zero] at heq
  have divEq : divisor m₁ a = divisor m₂ a := hn 1112 (by omega)
  have actEq (i : Nat) (lt : i < a.count) : active m₁ a i ↔ active m₂ a i := by
    unfold active proposer
    simp only [Nat.add_assoc]
    rw [heq,hn _ (by omega)]
  have idxEq (i : Nat) (lt : i < a.count) : index m₁ a i = index m₂ a i := by
    unfold index proposer
    simp only [Nat.add_assoc]
    exact hn _ (by omega)
  have balEq (j : Nat) (lt : j < a.size) : balance m₁ a j = balance m₂ a j := by
    unfold balance row
    simp only [Nat.add_assoc]
    exact hv _ (by omega)
  constructor
  · have ends (l : Bool) : pathEnd e₁ m₁ a l = pathEnd e₂ m₂ a l := by
      simp only [pathEnd,invalidLog,divEq,hp.1,successLog,emptyLog]
    have aux (i n b : Nat) (l : Bool) (fit : i+n ≤ a.count) :
        path e₁ m₁ a i n b l = path e₂ m₂ a i n b l := by
      induction n generalizing i b l with
      | zero => simp only [path,ends,hp.1,successLog,emptyLog]
      | succ n ih =>
        have lt : i < a.count := by omega
        have same (b : Nat) (l : Bool) := ih (i+1) b l (by omega)
        rw [path,path,pathBody,pathBody]
        have idx := idxEq i lt
        by_cases inside : index m₂ a i < a.size
        · simp only [idx,actEq i lt,balEq _ inside,pathAdvance,overflowLog,same,hp.1,successLog,emptyLog]
        · simp only [idx,actEq i lt,ite_eq_right inside,pathAdvance,same,hp.1,successLog,emptyLog]
    simp only [trace,aux 0 a.count 0 false (by omega),hp.1,successLog,emptyLog]

  · have ends (l : Bool) : itemsEnd e₁ m₁ a l = itemsEnd e₂ m₂ a l := by
      simp only [itemsEnd,invalidLog,divEq,exitData,returnData,hp.2.2.2.2.2.1]
    have aux (i n b : Nat) (l : Bool) (fit : i+n ≤ a.count) :
        items e₁ m₁ a i n b l = items e₂ m₂ a i n b l := by
      induction n generalizing i b l with
      | zero => simp only [items,ends,exitData,returnData,hp.2.2.2.2.2.1]
      | succ n ih =>
        have lt : i < a.count := by omega
        have same (b : Nat) (l : Bool) := ih (i+1) b l (by omega)
        rw [items,items,itemsBody,itemsBody]
        have idx := idxEq i lt
        by_cases inside : index m₂ a i < a.size
        · simp only [idx,actEq i lt,balEq _ inside,itemsAdvance,overflowLog,same,exitData,returnData,hp.2.2.2.2.2.1]
        · simp only [idx,actEq i lt,ite_eq_right inside,itemsAdvance,same,exitData,returnData,hp.2.2.2.2.2.1]
    simp only [accesses,aux 0 a.count 0 false (by omega),exitData,returnData,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeCustody.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x24000, 0x28000, 0x30000, 4408, 4256, 4408, 0, 4256, 0⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimal)).write 0x21160 0x38).write 0x21161 0x11).write 0x25090 0xa0).write 0x25091 0x10
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.node)).set .rdx
      (addr args.epoch)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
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
      · change ¬(Within 0x20038 4408 p ∨ Within 0x24000 4256 p ∨ Within 0x28000 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodeCustody
