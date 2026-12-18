import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.ProduceTakesSlashing
import LanternModels.X86_64.lantern_produce_takes_slashingImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProduceTakesSlashing

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceTakesSlashing Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_produce_takes_slashing.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := budget a



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private def i3 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (464)), 6⟩
private def i9 : Instr := ⟨.jcc .b (211), 6⟩
private def i15 : Instr := ⟨.bin .test .q (.reg .rax) (.imm (7)), 6⟩
private def i21 : Instr := ⟨.jcc .ne (199), 6⟩
private def i27 : Instr := ⟨.mov .d (.reg .r10) (.mem { base := some .rdi }), 3⟩
private def i30 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm (8)), 4⟩
private def i34 : Instr := ⟨.jcc .ne (186), 6⟩
private def i40 : Instr := ⟨.mov .d (.reg .r9) (.mem { base := some .rdi, disp := 4 }), 4⟩
private def i44 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm (236)), 7⟩
private def i51 : Instr := ⟨.jcc .b (169), 6⟩
private def i57 : Instr := ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩
private def i60 : Instr := ⟨.bin .and .q (.reg .r10) (.imm (7)), 4⟩
private def i64 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm (4)), 4⟩
private def i68 : Instr := ⟨.jcc .ne (152), 6⟩
private def i74 : Instr := ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩
private def i77 : Instr := ⟨.bin .add .q (.reg .r10) (.imm (228)), 7⟩
private def i84 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩
private def i87 : Instr := ⟨.jcc .a (133), 6⟩
private def i93 : Instr := ⟨.mov .d (.reg .r11) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def i97 : Instr := ⟨.bin .cmp .q (.reg .r11) (.imm (228)), 7⟩
private def i104 : Instr := ⟨.jcc .ne (120), 2⟩
private def i106 : Instr := ⟨.mov .d (.reg .r11) (.mem { base := some .rdi, index := some .r9 }), 4⟩
private def i110 : Instr := ⟨.bin .cmp .q (.reg .r11) (.imm (228)), 7⟩
private def i117 : Instr := ⟨.jcc .ne (107), 2⟩
private def i119 : Instr := ⟨.mov .d (.reg .r8) (.imm (236)), 6⟩
private def i125 : Instr := ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩
private def i128 : Instr := ⟨.mov .d (.reg .r11) (.mem { base := some .rdi, disp := 4 }), 4⟩
private def i132 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r11), 3⟩
private def i135 : Instr := ⟨.jcc .ae (89), 2⟩
private def i137 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rsi }), 3⟩
private def i140 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r11), 3⟩
private def i143 : Instr := ⟨.jcc .ae (81), 2⟩
private def i145 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, index := some .r8 }), 4⟩
private def i149 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, index := some .r9 }), 4⟩
private def i153 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩
private def i156 : Instr := ⟨.jcc .b (56), 2⟩
private def i158 : Instr := ⟨.jcc .a (60), 2⟩
private def i160 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
private def i163 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i167 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩
private def i170 : Instr := ⟨.jcc .ae (58), 2⟩
private def i172 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdx, index := some .r11 }), 4⟩
private def i176 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm (5)), 4⟩
private def i180 : Instr := ⟨.jcc .ne (10), 2⟩
private def i182 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdx, index := some .r11, disp := 24 }), 5⟩
private def i187 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩
private def i190 : Instr := ⟨.jcc .e (18), 2⟩
private def i192 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdx, index := some .r11, disp := 8 }), 5⟩
private def i197 : Instr := ⟨.bin .add .q (.reg .r10) (.imm (23)), 4⟩
private def i201 : Instr := ⟨.bin .and .q (.reg .r10) (.imm (-8)), 4⟩
private def i205 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩
private def i208 : Instr := ⟨.jmp (.rel (-47)), 2⟩
private def i210 : Instr := ⟨.bin .add .q (.reg .r9) (.imm (8)), 4⟩
private def i214 : Instr := ⟨.bin .add .q (.reg .r8) (.imm (8)), 4⟩
private def i218 : Instr := ⟨.jmp (.rel (-92)), 2⟩
private def i220 : Instr := ⟨.bin .add .q (.reg .r9) (.imm (8)), 4⟩
private def i224 : Instr := ⟨.jmp (.rel (-98)), 2⟩
private def i226 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i228 : Instr := ⟨.jmp (.rel (5)), 2⟩
private def i230 : Instr := ⟨.mov .d (.reg .rax) (.imm (1)), 5⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48,0x8b,0x06]),
   (3, i3, [0x48,0x3d,0xd0,0x01,0x00,0x00]),
   (9, i9, [0x0f,0x82,0xd3,0x00,0x00,0x00]),
   (15, i15, [0x48,0xa9,0x07,0x00,0x00,0x00]),
   (21, i21, [0x0f,0x85,0xc7,0x00,0x00,0x00]),
   (27, i27, [0x44,0x8b,0x17]),
   (30, i30, [0x49,0x83,0xfa,0x08]),
   (34, i34, [0x0f,0x85,0xba,0x00,0x00,0x00]),
   (40, i40, [0x44,0x8b,0x4f,0x04]),
   (44, i44, [0x49,0x81,0xf9,0xec,0x00,0x00,0x00]),
   (51, i51, [0x0f,0x82,0xa9,0x00,0x00,0x00]),
   (57, i57, [0x4d,0x89,0xca]),
   (60, i60, [0x49,0x83,0xe2,0x07]),
   (64, i64, [0x49,0x83,0xfa,0x04]),
   (68, i68, [0x0f,0x85,0x98,0x00,0x00,0x00]),
   (74, i74, [0x4d,0x89,0xca]),
   (77, i77, [0x49,0x81,0xc2,0xe4,0x00,0x00,0x00]),
   (84, i84, [0x49,0x39,0xc2]),
   (87, i87, [0x0f,0x87,0x85,0x00,0x00,0x00]),
   (93, i93, [0x44,0x8b,0x5f,0x08]),
   (97, i97, [0x49,0x81,0xfb,0xe4,0x00,0x00,0x00]),
   (104, i104, [0x75,0x78]),
   (106, i106, [0x46,0x8b,0x1c,0x0f]),
   (110, i110, [0x49,0x81,0xfb,0xe4,0x00,0x00,0x00]),
   (117, i117, [0x75,0x6b]),
   (119, i119, [0x41,0xb8,0xec,0x00,0x00,0x00]),
   (125, i125, [0x4d,0x89,0xd1]),
   (128, i128, [0x44,0x8b,0x5f,0x04]),
   (132, i132, [0x4d,0x39,0xd8]),
   (135, i135, [0x73,0x59]),
   (137, i137, [0x4c,0x8b,0x1e]),
   (140, i140, [0x4d,0x39,0xd9]),
   (143, i143, [0x73,0x51]),
   (145, i145, [0x4a,0x8b,0x04,0x07]),
   (149, i149, [0x4e,0x8b,0x14,0x0f]),
   (153, i153, [0x4c,0x39,0xd0]),
   (156, i156, [0x72,0x38]),
   (158, i158, [0x77,0x3c]),
   (160, i160, [0x45,0x31,0xdb]),
   (163, i163, [0x4c,0x8b,0x56,0x08]),
   (167, i167, [0x4d,0x39,0xd3]),
   (170, i170, [0x73,0x3a]),
   (172, i172, [0x4e,0x8b,0x14,0x1a]),
   (176, i176, [0x49,0x83,0xfa,0x05]),
   (180, i180, [0x75,0x0a]),
   (182, i182, [0x4e,0x8b,0x54,0x1a,0x18]),
   (187, i187, [0x49,0x39,0xc2]),
   (190, i190, [0x74,0x12]),
   (192, i192, [0x4e,0x8b,0x54,0x1a,0x08]),
   (197, i197, [0x49,0x83,0xc2,0x17]),
   (201, i201, [0x49,0x83,0xe2,0xf8]),
   (205, i205, [0x4d,0x01,0xd3]),
   (208, i208, [0xeb,0xd1]),
   (210, i210, [0x49,0x83,0xc1,0x08]),
   (214, i214, [0x49,0x83,0xc0,0x08]),
   (218, i218, [0xeb,0xa4]),
   (220, i220, [0x49,0x83,0xc1,0x08]),
   (224, i224, [0xeb,0x9e]),
   (226, i226, [0x31,0xc0]),
   (228, i228, [0xeb,0x05]),
   (230, i230, [0xb8,0x01,0x00,0x00,0x00]),
   (235, publish, [0x48,0x89,0x01]),
   (238, zeroStatus, [0x31,0xc0]),
   (240, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 241 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded imageBytes e.base (output e a v) := by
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
    (fits : i + op.len ≤ 241) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 241)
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

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (outArg : s.regs.get .rcx = addr a.out) (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,outArg]

private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+235,publish),(e.base+238,zeroStatus),(e.base+240,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 235 e.cpu.mem)
    (out : b.regs.get .rcx = addr a.out) (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 235 v b c B hc out val
  obtain ⟨D,z,_⟩ := zeroStatusWrite C hd
  have last := done he ha v 240 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem shortRead {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} {i : Nat} (h : At e s i e.cpu.mem) (v : Val) (p : Nat) (fit : Fits p 4) :
    Value.writeView .d v (s.mem.readSize .d (addr p)) = addr (u32At m p) := by
  have ptr := readN_toNat_eq_readLE e.cpu.mem m p 4 ha.2.memory fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt m p 4
  rw [h.memory]
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.trunc,BitVec.toNat_and]
  change (e.cpu.mem.readN (addr p) 4).toNat &&& (2^32-1) = (addr (readLE m p 4)).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod,ptr,BitVec.toNat_ofNat]
  omega


private theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem atLeast (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem unequal (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) :=
  congrArg Bool.not (cc_eq a b f)

private theorem testLow (a : Val) (bit : Bool) (f : Flags) :
    Cc.eval .ne (Flags.logic .q a bit f) = !decide (a = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

variable {e : Env} {m : Memory} {a : Args}

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i0Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) ((464 : Val)) s.flags)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+6) mem ∧ b.flags = Flags.sub .q (s.regs.get .rax) ((464 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i3Step h.live]
  exact ⟨h.same (len := 6) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump9 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 9 e.cpu.mem) (ht : t = step i9 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 226 else 15) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 15 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (211) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (211)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 15} := by
    rw [ht,i9,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i15Step {s : Cpu} (h : s.ms = none) :
    X86.step i15 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& (7 : Val)) s.undefBit.1 s.flags)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i15Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i15 s) :
    At e b (i+6) mem ∧ b.flags = Flags.logic .q (s.regs.get .rax &&& (7 : Val)) s.undefBit.1 s.flags ∧ b.regs = s.regs := by
  rw [hb,i15Step h.live]
  exact ⟨h.same (len := 6) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump21 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 21 e.cpu.mem) (ht : t = step i21 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 226 else 27) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 27 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (199) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (199)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 27} := by
    rw [ht,i21,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s =
      (s.setReg .d .r10 (s.mem.readSize .d (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i27Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (Value.writeView .d (s.regs.get .r10) (s.mem.readSize .d (s.regs.get .rdi))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) ((8 : Val)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i30Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+4) mem ∧ b.flags = Flags.sub .q (s.regs.get .r10) ((8 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i30Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump34 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 34 e.cpu.mem) (ht : t = step i34 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 226 else 40) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 40 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (186) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (186)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 40} := by
    rw [ht,i34,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i40Step {s : Cpu} (h : s.ms = none) :
    X86.step i40 s =
      (s.setReg .d .r9 (s.mem.readSize .d (s.regs.get .rdi + addr 4))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i40Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (Value.writeView .d (s.regs.get .r9) (s.mem.readSize .d (s.regs.get .rdi + addr 4))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i40Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i44Step {s : Cpu} (h : s.ms = none) :
    X86.step i44 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) ((236 : Val)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i44Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+7) mem ∧ b.flags = Flags.sub .q (s.regs.get .r9) ((236 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i44Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump51 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 51 e.cpu.mem) (ht : t = step i51 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 226 else 57) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 57 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (169) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (169)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 57} := by
    rw [ht,i51,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s =
      (s.setReg .q .r10 (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i57Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r9) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i57Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& (7 : Val)) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 &&& (7 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i60Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 &&& (7 : Val)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i60Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i64Step {s : Cpu} (h : s.ms = none) :
    X86.step i64 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) ((4 : Val)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i64Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+4) mem ∧ b.flags = Flags.sub .q (s.regs.get .r10) ((4 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i64Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump68 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 68 e.cpu.mem) (ht : t = step i68 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 226 else 74) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 74 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (152) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (152)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 74} := by
    rw [ht,i68,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i74Step {s : Cpu} (h : s.ms = none) :
    X86.step i74 s =
      (s.setReg .q .r10 (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i74Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r9) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i74Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) ((228 : Val)) s.flags)).setReg .q .r10 (s.regs.get .r10 + (228 : Val))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i77Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + (228 : Val)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i77Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i84Step {s : Cpu} (h : s.ms = none) :
    X86.step i84 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i84Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i84 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r10) (s.regs.get .rax) s.flags ∧ b.regs = s.regs := by
  rw [hb,i84Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump87 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 87 e.cpu.mem) (ht : t = step i87 s)
    (taken : Bool) (flag : Cc.eval .a s.flags = taken) :
    At e t (if taken then 226 else 93) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 6 = e.base + addr 93 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (133) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (133)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 93} := by
    rw [ht,i87,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s =
      (s.setReg .d .r11 (s.mem.readSize .d (s.regs.get .rdi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i93Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (Value.writeView .d (s.regs.get .r11) (s.mem.readSize .d (s.regs.get .rdi + addr 8))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i97Step {s : Cpu} (h : s.ms = none) :
    X86.step i97 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) ((228 : Val)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i97,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i97Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i97 s) :
    At e b (i+7) mem ∧ b.flags = Flags.sub .q (s.regs.get .r11) ((228 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i97Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump104 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 104 e.cpu.mem) (ht : t = step i104 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 226 else 106) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 106 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (120) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (120)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 106} := by
    rw [ht,i104,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i106Step {s : Cpu} (h : s.ms = none) :
    X86.step i106 s =
      (s.setReg .d .r11 (s.mem.readSize .d (s.regs.get .rdi + s.regs.get .r9))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i106,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i106Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i106 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (Value.writeView .d (s.regs.get .r11) (s.mem.readSize .d (s.regs.get .rdi + s.regs.get .r9))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i106Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i110Step {s : Cpu} (h : s.ms = none) :
    X86.step i110 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) ((228 : Val)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i110Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i110 s) :
    At e b (i+7) mem ∧ b.flags = Flags.sub .q (s.regs.get .r11) ((228 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i110Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump117 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 117 e.cpu.mem) (ht : t = step i117 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 226 else 119) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 119 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (107) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (107)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 119} := by
    rw [ht,i117,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i119Step {s : Cpu} (h : s.ms = none) :
    X86.step i119 s =
      (s.setReg .d .r8 ((236 : Val))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i119,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i119Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i119 s) :
    At e b (i+6) mem ∧ b.regs.get .r8 = ((236 : Val)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i119Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i125Step {s : Cpu} (h : s.ms = none) :
    X86.step i125 s =
      (s.setReg .q .r9 (s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i125Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i125 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r10) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i125Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i128Step {s : Cpu} (h : s.ms = none) :
    X86.step i128 s =
      (s.setReg .d .r11 (s.mem.readSize .d (s.regs.get .rdi + addr 4))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i128,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i128Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i128 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (Value.writeView .d (s.regs.get .r11) (s.mem.readSize .d (s.regs.get .rdi + addr 4))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i128Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i132Step {s : Cpu} (h : s.ms = none) :
    X86.step i132 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i132,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i132Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i132 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r8) (s.regs.get .r11) s.flags ∧ b.regs = s.regs := by
  rw [hb,i132Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump135 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 135 e.cpu.mem) (ht : t = step i135 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 226 else 137) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 137 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (89) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (89)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 137} := by
    rw [ht,i135,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i137Step {s : Cpu} (h : s.ms = none) :
    X86.step i137 s =
      (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i137,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i137Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i137 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i137Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i140Step {s : Cpu} (h : s.ms = none) :
    X86.step i140 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i140,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i140Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i140 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r9) (s.regs.get .r11) s.flags ∧ b.regs = s.regs := by
  rw [hb,i140Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump143 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 143 e.cpu.mem) (ht : t = step i143 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 226 else 145) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 145 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (81) = e.base + addr 226 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (81)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨226,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 226 else e.base+addr 145} := by
    rw [ht,i143,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i145Step {s : Cpu} (h : s.ms = none) :
    X86.step i145 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i145Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i145 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i145Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i149Step {s : Cpu} (h : s.ms = none) :
    X86.step i149 s =
      (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r9))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i149,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i149Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i149 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r9)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i149Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i153Step {s : Cpu} (h : s.ms = none) :
    X86.step i153 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i153,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i153Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i153 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags ∧ b.regs = s.regs := by
  rw [hb,i153Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump156 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 156 e.cpu.mem) (ht : t = step i156 s)
    (taken : Bool) (flag : Cc.eval .b s.flags = taken) :
    At e t (if taken then 214 else 158) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 158 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (56) = e.base + addr 214 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (56)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨214,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 214 else e.base+addr 158} := by
    rw [ht,i156,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump158 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 158 e.cpu.mem) (ht : t = step i158 s)
    (taken : Bool) (flag : Cc.eval .a s.flags = taken) :
    At e t (if taken then 220 else 160) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 160 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (60) = e.base + addr 220 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (60)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨220,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 220 else e.base+addr 160} := by
    rw [ht,i158,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i160Step {s : Cpu} (h : s.ms = none) :
    X86.step i160 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (0) s.undefBit.1 s.flags)).setReg .d .r11 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i160,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i160Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i160 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (0) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i160Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i163Step {s : Cpu} (h : s.ms = none) :
    X86.step i163 s =
      (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i163,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i163Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i163 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i163Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i167Step {s : Cpu} (h : s.ms = none) :
    X86.step i167 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i167Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i167 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r11) (s.regs.get .r10) s.flags ∧ b.regs = s.regs := by
  rw [hb,i167Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump170 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 170 e.cpu.mem) (ht : t = step i170 s)
    (taken : Bool) (flag : Cc.eval .ae s.flags = taken) :
    At e t (if taken then 230 else 172) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 172 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (58) = e.base + addr 230 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (58)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨230,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 230 else e.base+addr 172} := by
    rw [ht,i170,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i172Step {s : Cpu} (h : s.ms = none) :
    X86.step i172 s =
      (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r11))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i172,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i172Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i172 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r11)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i172Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i176Step {s : Cpu} (h : s.ms = none) :
    X86.step i176 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) ((5 : Val)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i176,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i176Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i176 s) :
    At e b (i+4) mem ∧ b.flags = Flags.sub .q (s.regs.get .r10) ((5 : Val)) s.flags ∧ b.regs = s.regs := by
  rw [hb,i176Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump180 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 180 e.cpu.mem) (ht : t = step i180 s)
    (taken : Bool) (flag : Cc.eval .ne s.flags = taken) :
    At e t (if taken then 192 else 182) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 182 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (10) = e.base + addr 192 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (10)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨192,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 192 else e.base+addr 182} := by
    rw [ht,i180,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i182Step {s : Cpu} (h : s.ms = none) :
    X86.step i182 s =
      (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r11 + addr 24))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i182,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i182Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i182 s) :
    At e b (i+5) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r11 + addr 24)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i182Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i187Step {s : Cpu} (h : s.ms = none) :
    X86.step i187 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i187,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i187Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i187 s) :
    At e b (i+3) mem ∧ b.flags = Flags.sub .q (s.regs.get .r10) (s.regs.get .rax) s.flags ∧ b.regs = s.regs := by
  rw [hb,i187Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem jump190 {s t : Cpu}
    (ha : admitted e m a) (h : At e s 190 e.cpu.mem) (ht : t = step i190 s)
    (taken : Bool) (flag : Cc.eval .e s.flags = taken) :
    At e t (if taken then 210 else 192) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 192 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (18) = e.base + addr 210 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (18)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨210,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if taken then e.base+addr 210 else e.base+addr 192} := by
    rw [ht,i190,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i192Step {s : Cpu} (h : s.ms = none) :
    X86.step i192 s =
      (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r11 + addr 8))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i192,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i192Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i192 s) :
    At e b (i+5) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r11 + addr 8)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i192Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i197Step {s : Cpu} (h : s.ms = none) :
    X86.step i197 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) ((23 : Val)) s.flags)).setReg .q .r10 (s.regs.get .r10 + (23 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i197,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i197Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i197 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + (23 : Val)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i197Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i201Step {s : Cpu} (h : s.ms = none) :
    X86.step i201 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& (-8 : Val)) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 &&& (-8 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i201,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i201Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i201 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 &&& (-8 : Val)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i201Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i205Step {s : Cpu} (h : s.ms = none) :
    X86.step i205 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r11) (s.regs.get .r10) s.flags)).setReg .q .r11 (s.regs.get .r11 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i205,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i205Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i205 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i205Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump208 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 208 e.cpu.mem) (ht : t = step i208 s) :
    At e t 163 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-47) = e.base + addr 163 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-47)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨163,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i208,step_jmp_rel (-47) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem i210Step {s : Cpu} (h : s.ms = none) :
    X86.step i210 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) ((8 : Val)) s.flags)).setReg .q .r9 (s.regs.get .r9 + (8 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i210,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i210Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i210 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (8 : Val)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i210Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i214Step {s : Cpu} (h : s.ms = none) :
    X86.step i214 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) ((8 : Val)) s.flags)).setReg .q .r8 (s.regs.get .r8 + (8 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i214,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i214Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i214 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (8 : Val)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i214Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump218 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 218 e.cpu.mem) (ht : t = step i218 s) :
    At e t 128 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-92) = e.base + addr 128 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-92)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨128,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i218,step_jmp_rel (-92) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem i220Step {s : Cpu} (h : s.ms = none) :
    X86.step i220 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) ((8 : Val)) s.flags)).setReg .q .r9 (s.regs.get .r9 + (8 : Val))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i220,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i220Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i220 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (8 : Val)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i220Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump224 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 224 e.cpu.mem) (ht : t = step i224 s) :
    At e t 128 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-98) = e.base + addr 128 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-98)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨128,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i224,step_jmp_rel (-98) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem i226Step {s : Cpu} (h : s.ms = none) :
    X86.step i226 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (0) s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i226,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i226Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i226 s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i226Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump228 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 228 e.cpu.mem) (ht : t = step i228 s) :
    At e t 235 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (5) = e.base + addr 235 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (5)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨235,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i228,step_jmp_rel (5) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem i230Step {s : Cpu} (h : s.ms = none) :
    X86.step i230 s =
      (s.setReg .d .rax ((1 : Val))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i230,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i230Write {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i230 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = ((1 : Val)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i230Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def instructions : Array (Nat × Instr) :=
  #[(0,i0),
    (3,i3),
    (9,i9),
    (15,i15),
    (21,i21),
    (27,i27),
    (30,i30),
    (34,i34),
    (40,i40),
    (44,i44),
    (51,i51),
    (57,i57),
    (60,i60),
    (64,i64),
    (68,i68),
    (74,i74),
    (77,i77),
    (84,i84),
    (87,i87),
    (93,i93),
    (97,i97),
    (104,i104),
    (106,i106),
    (110,i110),
    (117,i117),
    (119,i119),
    (125,i125),
    (128,i128),
    (132,i132),
    (135,i135),
    (137,i137),
    (140,i140),
    (143,i143),
    (145,i145),
    (149,i149),
    (153,i153),
    (156,i156),
    (158,i158),
    (160,i160),
    (163,i163),
    (167,i167),
    (170,i170),
    (172,i172),
    (176,i176),
    (180,i180),
    (182,i182),
    (187,i187),
    (190,i190),
    (192,i192),
    (197,i197),
    (201,i201),
    (205,i205),
    (208,i208),
    (210,i210),
    (214,i214),
    (218,i218),
    (220,i220),
    (224,i224),
    (226,i226),
    (228,i228),
    (230,i230),
    (235,publish),
    (238,zeroStatus),
    (240,returnInstr)]

def logRow (e : Env) (r : Row) : Val × Instr :=
  let op := instructions[r.1]?.getD (0,returnInstr)
  (e.base+addr op.1,op.2)

def dataRow (a : Args) (r : Row) : List DataAccess :=
  match r.2 with
    | .quiet => []
    | .src d k => [⟨false,addr (a.bytes+d),k⟩]
    | .len d => [⟨false,addr (a.lengths+d),8⟩]
    | .draftWord d => [⟨false,addr (a.records+d),8⟩]
    | .flag => [⟨true,addr a.out,8⟩]

def dataLog (e : Env) (a : Args) (rows : List Row) :=
  rows.flatMap (dataRow a) ++ [⟨false,e.cpu.regs.get .rsp,8⟩]

def trace (e : Env) (a : Args) := (path .amd a).map (logRow e)
def accesses (e : Env) (a : Args) := dataLog e a (path .amd a)

private def W (e : Env) (_m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun k n rows => match k with
  | .p0 => ∀ s, At e s 0 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p1 => ∀ s, At e s 15 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .rax = addr (a.size) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p2 => ∀ s, At e s 27 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .rax = addr (a.size) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p3 => ∀ s, At e s 40 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .rax = addr (a.size) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p4 => ∀ s, At e s 57 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .rax = addr (a.size) → s.regs.get .r9 = addr (a.mid) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p5 => ∀ s, At e s 74 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .rax = addr (a.size) → s.regs.get .r9 = addr (a.mid) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p6 => ∀ s, At e s 93 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r9 = addr (a.mid) → s.regs.get .r10 = addr (a.mid+228) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p7 => ∀ s, At e s 106 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r9 = addr (a.mid) → s.regs.get .r10 = addr (a.mid+228) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p8 => ∀ s, At e s 119 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r9 = addr (a.mid) → s.regs.get .r10 = addr (a.mid+228) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p9 i j => ∀ s, At e s 128 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p10 i j => ∀ s, At e s 137 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p11 i j => ∀ s, At e s 145 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p12 i j x y => ∀ s, At e s 158 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      s.regs.get .rax = addr (x) → Cc.eval .a s.flags = decide (y < x) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p13 i j x => ∀ s, At e s 160 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      s.regs.get .rax = addr (x) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p14 i j x p => ∀ s, At e s 163 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      s.regs.get .rax = addr (x) → s.regs.get .r11 = addr (p) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p15 i j x p => ∀ s, At e s 172 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      s.regs.get .rax = addr (x) → s.regs.get .r11 = addr (p) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p16 i j x p => ∀ s, At e s 182 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      s.regs.get .rax = addr (x) → s.regs.get .r11 = addr (p) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p17 i j x p => ∀ s, At e s 192 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      s.regs.get .rax = addr (x) → s.regs.get .r11 = addr (p) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p18 i j => ∀ s, At e s 210 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p19 i j => ∀ s, At e s 214 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p20 i j => ∀ s, At e s 220 e.cpu.mem →
      s.regs.get .rdi = addr (a.bytes) → s.regs.get .rsi = addr (a.lengths) → s.regs.get .rdx = addr (a.records) →
      s.regs.get .rcx = addr (a.out) → s.regs.get .r8 = addr (i) → s.regs.get .r9 = addr (j) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p21 => ∀ s, At e s 226 e.cpu.mem →
      s.regs.get .rcx = addr (a.out) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)
  | .p22 => ∀ s, At e s 230 e.cpu.mem →
      s.regs.get .rcx = addr (a.out) →
      Runs e a s n (rows.map (logRow e)) (dataLog e a rows)

private theorem checkSizeTo21 (ha : admitted e m a) (he : Entry m a) (test : a.size < 464)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p0) vout (checkSize .amd ++ tail) := by
  intro s0 H0 R0_rdi R0_rsi R0_rdx R0_rcx
  obtain ⟨s1,E1⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H1,D1,K1⟩ := i0Write H0 E1
  have loc1 : s0.regs.get .rsi = addr (a.lengths) := by
    rw [R0_rsi] <;> rfl
  have obs1 : accessOf i0 s0 = [⟨false,addr (a.lengths),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc1
  have fit1 : Fits (a.lengths) 8 := by
    have hf := he.lengthsFit
    unfold Fits at hf ⊢
    omega
  have R1_rax : s1.regs.get .rax = addr (a.size) := by
    rw [D1,loc1,H0.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit1,he.sizeEq] <;> rfl
  obtain ⟨s2,E2⟩ : ∃ b, b = step i3 s1 := ⟨_,rfl⟩
  obtain ⟨H2,D2,K2⟩ := i3Write H1 E2
  have C2 : s2.flags = Flags.sub .q (addr (a.size)) (addr (464)) s1.flags := by
    rw [D2,R1_rax] <;> rfl
  obtain ⟨s3,E3⟩ : ∃ b, b = step i9 s2 := ⟨_,rfl⟩
  have small := he.small
  have B2 : Cc.eval .b s2.flags = true := by
    rw [C2,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (464) < 2^64)] <;> omega
  obtain ⟨H3,K3,Q3⟩ := jump9 ha H2 E3 true B2
  have run3 := rest s3 H3
    (by rw [K3,K2,K1 .rcx (by decide),R0_rcx])
  have run2 := prepend ha H2 (loaded ha H2) (op := i9) rfl (by decide) E3
    rfl rfl rfl (items := []) rfl run3
  have run1 := prepend ha H1 (loaded ha H1) (op := i3) rfl (by decide) E2
    rfl rfl rfl (items := []) rfl run2
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) E1
    rfl rfl rfl obs1 run1
  exact run0

private theorem checkSizeTo1 (ha : admitted e m a) (he : Entry m a) (test : ¬(a.size < 464))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p1) vout tail) :
    (W e m a) (.p0) vout (checkSize .amd ++ tail) := by
  intro s0 H0 R0_rdi R0_rsi R0_rdx R0_rcx
  obtain ⟨s1,E1⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H1,D1,K1⟩ := i0Write H0 E1
  have loc1 : s0.regs.get .rsi = addr (a.lengths) := by
    rw [R0_rsi] <;> rfl
  have obs1 : accessOf i0 s0 = [⟨false,addr (a.lengths),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc1
  have fit1 : Fits (a.lengths) 8 := by
    have hf := he.lengthsFit
    unfold Fits at hf ⊢
    omega
  have R1_rax : s1.regs.get .rax = addr (a.size) := by
    rw [D1,loc1,H0.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit1,he.sizeEq] <;> rfl
  obtain ⟨s2,E2⟩ : ∃ b, b = step i3 s1 := ⟨_,rfl⟩
  obtain ⟨H2,D2,K2⟩ := i3Write H1 E2
  have C2 : s2.flags = Flags.sub .q (addr (a.size)) (addr (464)) s1.flags := by
    rw [D2,R1_rax] <;> rfl
  obtain ⟨s3,E3⟩ : ∃ b, b = step i9 s2 := ⟨_,rfl⟩
  have small := he.small
  have B2 : Cc.eval .b s2.flags = false := by
    rw [C2,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (464) < 2^64)] <;> omega
  obtain ⟨H3,K3,Q3⟩ := jump9 ha H2 E3 false B2
  have run3 := rest s3 H3
    (by rw [K3,K2,K1 .rdi (by decide),R0_rdi])
    (by rw [K3,K2,K1 .rsi (by decide),R0_rsi])
    (by rw [K3,K2,K1 .rdx (by decide),R0_rdx])
    (by rw [K3,K2,K1 .rcx (by decide),R0_rcx])
    (by rw [K3,K2,R1_rax])
  have run2 := prepend ha H2 (loaded ha H2) (op := i9) rfl (by decide) E3
    rfl rfl rfl (items := []) rfl run3
  have run1 := prepend ha H1 (loaded ha H1) (op := i3) rfl (by decide) E2
    rfl rfl rfl (items := []) rfl run2
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) E1
    rfl rfl rfl obs1 run1
  exact run0

private theorem checkAlignmentTo21 (ha : admitted e m a) (_he : Entry m a) (test : a.size % 8 ≠ 0)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p1) vout (checkAlignment .amd ++ tail) := by
  intro s3 H3 R3_rdi R3_rsi R3_rdx R3_rcx R3_rax
  obtain ⟨s4,E4⟩ : ∃ b, b = step i15 s3 := ⟨_,rfl⟩
  obtain ⟨H4,D4,K4⟩ := i15Write H3 E4
  have C4 : s4.flags = Flags.logic .q (addr (a.size % 8)) s3.undefBit.1 s3.flags := by
    rw [D4,R3_rax,show (7 : Val) = 7#64 from rfl,lowBits]
  obtain ⟨s5,E5⟩ : ∃ b, b = step i21 s4 := ⟨_,rfl⟩
  have B4 : Cc.eval .ne s4.flags = true := by
    rw [C4,testLow,show (0 : Val) = addr 0 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size % 8) < 2^64), addrVal (by omega : (0) < 2^64)] <;> omega
  obtain ⟨H5,K5,Q5⟩ := jump21 ha H4 E5 true B4
  have run5 := rest s5 H5
    (by rw [K5,K4,R3_rcx])
  have run4 := prepend ha H4 (loaded ha H4) (op := i21) rfl (by decide) E5
    rfl rfl rfl (items := []) rfl run5
  have run3 := prepend ha H3 (loaded ha H3) (op := i15) rfl (by decide) E4
    rfl rfl rfl (items := []) rfl run4
  exact run3

private theorem checkAlignmentTo2 (ha : admitted e m a) (_he : Entry m a) (test : ¬(a.size % 8 ≠ 0))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p2) vout tail) :
    (W e m a) (.p1) vout (checkAlignment .amd ++ tail) := by
  intro s3 H3 R3_rdi R3_rsi R3_rdx R3_rcx R3_rax
  obtain ⟨s4,E4⟩ : ∃ b, b = step i15 s3 := ⟨_,rfl⟩
  obtain ⟨H4,D4,K4⟩ := i15Write H3 E4
  have C4 : s4.flags = Flags.logic .q (addr (a.size % 8)) s3.undefBit.1 s3.flags := by
    rw [D4,R3_rax,show (7 : Val) = 7#64 from rfl,lowBits]
  obtain ⟨s5,E5⟩ : ∃ b, b = step i21 s4 := ⟨_,rfl⟩
  have B4 : Cc.eval .ne s4.flags = false := by
    rw [C4,testLow,show (0 : Val) = addr 0 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size % 8) < 2^64), addrVal (by omega : (0) < 2^64)] <;> omega
  obtain ⟨H5,K5,Q5⟩ := jump21 ha H4 E5 false B4
  have run5 := rest s5 H5
    (by rw [K5,K4,R3_rdi])
    (by rw [K5,K4,R3_rsi])
    (by rw [K5,K4,R3_rdx])
    (by rw [K5,K4,R3_rcx])
    (by rw [K5,K4,R3_rax])
  have run4 := prepend ha H4 (loaded ha H4) (op := i21) rfl (by decide) E5
    rfl rfl rfl (items := []) rfl run5
  have run3 := prepend ha H3 (loaded ha H3) (op := i15) rfl (by decide) E4
    rfl rfl rfl (items := []) rfl run4
  exact run3

private theorem checkFirstTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : a.firstOffset ≠ 8)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p2) vout (checkFirst .amd ++ tail) := by
  intro s5 H5 R5_rdi R5_rsi R5_rdx R5_rcx R5_rax
  obtain ⟨s6,E6⟩ : ∃ b, b = step i27 s5 := ⟨_,rfl⟩
  obtain ⟨H6,D6,K6⟩ := i27Write H5 E6
  have loc6 : s5.regs.get .rdi = addr (a.bytes) := by
    rw [R5_rdi] <;> rfl
  have obs6 : accessOf i27 s5 = [⟨false,addr (a.bytes),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc6
  have fit6 : Fits (a.bytes) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R6_r10 : s6.regs.get .r10 = addr (a.firstOffset) := by
    rw [D6,loc6,shortRead ha H5 _ _ fit6,(he.offsets h0).1] <;> rfl
  obtain ⟨s7,E7⟩ : ∃ b, b = step i30 s6 := ⟨_,rfl⟩
  obtain ⟨H7,D7,K7⟩ := i30Write H6 E7
  have C7 : s7.flags = Flags.sub .q (addr (a.firstOffset)) (addr (8)) s6.flags := by
    rw [D7,R6_r10] <;> rfl
  obtain ⟨s8,E8⟩ : ∃ b, b = step i34 s7 := ⟨_,rfl⟩
  have small := u32At_lt m a.bytes
  rw [(he.offsets h0).1] at small
  have B7 : Cc.eval .ne s7.flags = true := by
    rw [C7,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.firstOffset) < 2^64), addrVal (by omega : (8) < 2^64)] <;> omega
  obtain ⟨H8,K8,Q8⟩ := jump34 ha H7 E8 true B7
  have run8 := rest s8 H8
    (by rw [K8,K7,K6 .rcx (by decide),R5_rcx])
  have run7 := prepend ha H7 (loaded ha H7) (op := i34) rfl (by decide) E8
    rfl rfl rfl (items := []) rfl run8
  have run6 := prepend ha H6 (loaded ha H6) (op := i30) rfl (by decide) E7
    rfl rfl rfl (items := []) rfl run7
  have run5 := prepend ha H5 (loaded ha H5) (op := i27) rfl (by decide) E6
    rfl rfl rfl obs6 run6
  exact run5

private theorem checkFirstTo3 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : ¬(a.firstOffset ≠ 8))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p3) vout tail) :
    (W e m a) (.p2) vout (checkFirst .amd ++ tail) := by
  intro s5 H5 R5_rdi R5_rsi R5_rdx R5_rcx R5_rax
  obtain ⟨s6,E6⟩ : ∃ b, b = step i27 s5 := ⟨_,rfl⟩
  obtain ⟨H6,D6,K6⟩ := i27Write H5 E6
  have loc6 : s5.regs.get .rdi = addr (a.bytes) := by
    rw [R5_rdi] <;> rfl
  have obs6 : accessOf i27 s5 = [⟨false,addr (a.bytes),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc6
  have fit6 : Fits (a.bytes) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R6_r10 : s6.regs.get .r10 = addr (a.firstOffset) := by
    rw [D6,loc6,shortRead ha H5 _ _ fit6,(he.offsets h0).1] <;> rfl
  obtain ⟨s7,E7⟩ : ∃ b, b = step i30 s6 := ⟨_,rfl⟩
  obtain ⟨H7,D7,K7⟩ := i30Write H6 E7
  have C7 : s7.flags = Flags.sub .q (addr (a.firstOffset)) (addr (8)) s6.flags := by
    rw [D7,R6_r10] <;> rfl
  obtain ⟨s8,E8⟩ : ∃ b, b = step i34 s7 := ⟨_,rfl⟩
  have small := u32At_lt m a.bytes
  rw [(he.offsets h0).1] at small
  have B7 : Cc.eval .ne s7.flags = false := by
    rw [C7,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.firstOffset) < 2^64), addrVal (by omega : (8) < 2^64)] <;> omega
  obtain ⟨H8,K8,Q8⟩ := jump34 ha H7 E8 false B7
  have run8 := rest s8 H8
    (by rw [K8,K7,K6 .rdi (by decide),R5_rdi])
    (by rw [K8,K7,K6 .rsi (by decide),R5_rsi])
    (by rw [K8,K7,K6 .rdx (by decide),R5_rdx])
    (by rw [K8,K7,K6 .rcx (by decide),R5_rcx])
    (by rw [K8,K7,K6 .rax (by decide),R5_rax])
  have run7 := prepend ha H7 (loaded ha H7) (op := i34) rfl (by decide) E8
    rfl rfl rfl (items := []) rfl run8
  have run6 := prepend ha H6 (loaded ha H6) (op := i30) rfl (by decide) E7
    rfl rfl rfl (items := []) rfl run7
  have run5 := prepend ha H5 (loaded ha H5) (op := i27) rfl (by decide) E6
    rfl rfl rfl obs6 run6
  exact run5

private theorem checkMiddleTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : a.mid < 236)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p3) vout (checkMiddle .amd ++ tail) := by
  intro s8 H8 R8_rdi R8_rsi R8_rdx R8_rcx R8_rax
  obtain ⟨s9,E9⟩ : ∃ b, b = step i40 s8 := ⟨_,rfl⟩
  obtain ⟨H9,D9,K9⟩ := i40Write H8 E9
  have loc9 : s8.regs.get .rdi + addr 4 = addr (a.bytes+4) := by
    rw [R8_rdi,← BitVec.ofNat_add] <;> rfl
  have obs9 : accessOf i40 s8 = [⟨false,addr (a.bytes+4),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i40,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc9
  have fit9 : Fits (a.bytes+4) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R9_r9 : s9.regs.get .r9 = addr (a.mid) := by
    rw [D9,loc9,shortRead ha H8 _ _ fit9,(he.offsets h0).2] <;> rfl
  obtain ⟨s10,E10⟩ : ∃ b, b = step i44 s9 := ⟨_,rfl⟩
  obtain ⟨H10,D10,K10⟩ := i44Write H9 E10
  have C10 : s10.flags = Flags.sub .q (addr (a.mid)) (addr (236)) s9.flags := by
    rw [D10,R9_r9] <;> rfl
  obtain ⟨s11,E11⟩ : ∃ b, b = step i51 s10 := ⟨_,rfl⟩
  have small := u32At_lt m (a.bytes+4)
  rw [(he.offsets h0).2] at small
  have B10 : Cc.eval .b s10.flags = true := by
    rw [C10,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid) < 2^64), addrVal (by omega : (236) < 2^64)] <;> omega
  obtain ⟨H11,K11,Q11⟩ := jump51 ha H10 E11 true B10
  have run11 := rest s11 H11
    (by rw [K11,K10,K9 .rcx (by decide),R8_rcx])
  have run10 := prepend ha H10 (loaded ha H10) (op := i51) rfl (by decide) E11
    rfl rfl rfl (items := []) rfl run11
  have run9 := prepend ha H9 (loaded ha H9) (op := i44) rfl (by decide) E10
    rfl rfl rfl (items := []) rfl run10
  have run8 := prepend ha H8 (loaded ha H8) (op := i40) rfl (by decide) E9
    rfl rfl rfl obs9 run9
  exact run8

private theorem checkMiddleTo4 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : ¬(a.mid < 236))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p4) vout tail) :
    (W e m a) (.p3) vout (checkMiddle .amd ++ tail) := by
  intro s8 H8 R8_rdi R8_rsi R8_rdx R8_rcx R8_rax
  obtain ⟨s9,E9⟩ : ∃ b, b = step i40 s8 := ⟨_,rfl⟩
  obtain ⟨H9,D9,K9⟩ := i40Write H8 E9
  have loc9 : s8.regs.get .rdi + addr 4 = addr (a.bytes+4) := by
    rw [R8_rdi,← BitVec.ofNat_add] <;> rfl
  have obs9 : accessOf i40 s8 = [⟨false,addr (a.bytes+4),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i40,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc9
  have fit9 : Fits (a.bytes+4) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R9_r9 : s9.regs.get .r9 = addr (a.mid) := by
    rw [D9,loc9,shortRead ha H8 _ _ fit9,(he.offsets h0).2] <;> rfl
  obtain ⟨s10,E10⟩ : ∃ b, b = step i44 s9 := ⟨_,rfl⟩
  obtain ⟨H10,D10,K10⟩ := i44Write H9 E10
  have C10 : s10.flags = Flags.sub .q (addr (a.mid)) (addr (236)) s9.flags := by
    rw [D10,R9_r9] <;> rfl
  obtain ⟨s11,E11⟩ : ∃ b, b = step i51 s10 := ⟨_,rfl⟩
  have small := u32At_lt m (a.bytes+4)
  rw [(he.offsets h0).2] at small
  have B10 : Cc.eval .b s10.flags = false := by
    rw [C10,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid) < 2^64), addrVal (by omega : (236) < 2^64)] <;> omega
  obtain ⟨H11,K11,Q11⟩ := jump51 ha H10 E11 false B10
  have run11 := rest s11 H11
    (by rw [K11,K10,K9 .rdi (by decide),R8_rdi])
    (by rw [K11,K10,K9 .rsi (by decide),R8_rsi])
    (by rw [K11,K10,K9 .rdx (by decide),R8_rdx])
    (by rw [K11,K10,K9 .rcx (by decide),R8_rcx])
    (by rw [K11,K10,K9 .rax (by decide),R8_rax])
    (by rw [K11,K10,R9_r9])
  have run10 := prepend ha H10 (loaded ha H10) (op := i51) rfl (by decide) E11
    rfl rfl rfl (items := []) rfl run11
  have run9 := prepend ha H9 (loaded ha H9) (op := i44) rfl (by decide) E10
    rfl rfl rfl (items := []) rfl run10
  have run8 := prepend ha H8 (loaded ha H8) (op := i40) rfl (by decide) E9
    rfl rfl rfl obs9 run9
  exact run8

private theorem checkResidueTo21 (ha : admitted e m a) (_he : Entry m a)
    (_h0 : a.mid < 2^32) (test : a.mid % 8 ≠ 4)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p4) vout (checkResidue .amd ++ tail) := by
  intro s11 H11 R11_rdi R11_rsi R11_rdx R11_rcx R11_rax R11_r9
  obtain ⟨s12,E12⟩ : ∃ b, b = step i57 s11 := ⟨_,rfl⟩
  obtain ⟨H12,D12,K12⟩ := i57Write H11 E12
  have R12_r10 : s12.regs.get .r10 = addr (a.mid) := by
    rw [D12,R11_r9] <;> rfl
  obtain ⟨s13,E13⟩ : ∃ b, b = step i60 s12 := ⟨_,rfl⟩
  obtain ⟨H13,D13,K13⟩ := i60Write H12 E13
  have R13_r10 : s13.regs.get .r10 = addr (a.mid % 8) := by
    rw [D13,R12_r10,show (7 : Val) = 7#64 from rfl,lowBits] <;> rfl
  obtain ⟨s14,E14⟩ : ∃ b, b = step i64 s13 := ⟨_,rfl⟩
  obtain ⟨H14,D14,K14⟩ := i64Write H13 E14
  have C14 : s14.flags = Flags.sub .q (addr (a.mid % 8)) (addr (4)) s13.flags := by
    rw [D14,R13_r10] <;> rfl
  obtain ⟨s15,E15⟩ : ∃ b, b = step i68 s14 := ⟨_,rfl⟩
  have B14 : Cc.eval .ne s14.flags = true := by
    rw [C14,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid % 8) < 2^64), addrVal (by omega : (4) < 2^64)] <;> omega
  obtain ⟨H15,K15,Q15⟩ := jump68 ha H14 E15 true B14
  have run15 := rest s15 H15
    (by rw [K15,K14,K13 .rcx (by decide),K12 .rcx (by decide),R11_rcx])
  have run14 := prepend ha H14 (loaded ha H14) (op := i68) rfl (by decide) E15
    rfl rfl rfl (items := []) rfl run15
  have run13 := prepend ha H13 (loaded ha H13) (op := i64) rfl (by decide) E14
    rfl rfl rfl (items := []) rfl run14
  have run12 := prepend ha H12 (loaded ha H12) (op := i60) rfl (by decide) E13
    rfl rfl rfl (items := []) rfl run13
  have run11 := prepend ha H11 (loaded ha H11) (op := i57) rfl (by decide) E12
    rfl rfl rfl (items := []) rfl run12
  exact run11

private theorem checkResidueTo5 (ha : admitted e m a) (_he : Entry m a)
    (_h0 : a.mid < 2^32) (test : ¬(a.mid % 8 ≠ 4))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p5) vout tail) :
    (W e m a) (.p4) vout (checkResidue .amd ++ tail) := by
  intro s11 H11 R11_rdi R11_rsi R11_rdx R11_rcx R11_rax R11_r9
  obtain ⟨s12,E12⟩ : ∃ b, b = step i57 s11 := ⟨_,rfl⟩
  obtain ⟨H12,D12,K12⟩ := i57Write H11 E12
  have R12_r10 : s12.regs.get .r10 = addr (a.mid) := by
    rw [D12,R11_r9] <;> rfl
  obtain ⟨s13,E13⟩ : ∃ b, b = step i60 s12 := ⟨_,rfl⟩
  obtain ⟨H13,D13,K13⟩ := i60Write H12 E13
  have R13_r10 : s13.regs.get .r10 = addr (a.mid % 8) := by
    rw [D13,R12_r10,show (7 : Val) = 7#64 from rfl,lowBits] <;> rfl
  obtain ⟨s14,E14⟩ : ∃ b, b = step i64 s13 := ⟨_,rfl⟩
  obtain ⟨H14,D14,K14⟩ := i64Write H13 E14
  have C14 : s14.flags = Flags.sub .q (addr (a.mid % 8)) (addr (4)) s13.flags := by
    rw [D14,R13_r10] <;> rfl
  obtain ⟨s15,E15⟩ : ∃ b, b = step i68 s14 := ⟨_,rfl⟩
  have B14 : Cc.eval .ne s14.flags = false := by
    rw [C14,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid % 8) < 2^64), addrVal (by omega : (4) < 2^64)] <;> omega
  obtain ⟨H15,K15,Q15⟩ := jump68 ha H14 E15 false B14
  have run15 := rest s15 H15
    (by rw [K15,K14,K13 .rdi (by decide),K12 .rdi (by decide),R11_rdi])
    (by rw [K15,K14,K13 .rsi (by decide),K12 .rsi (by decide),R11_rsi])
    (by rw [K15,K14,K13 .rdx (by decide),K12 .rdx (by decide),R11_rdx])
    (by rw [K15,K14,K13 .rcx (by decide),K12 .rcx (by decide),R11_rcx])
    (by rw [K15,K14,K13 .rax (by decide),K12 .rax (by decide),R11_rax])
    (by rw [K15,K14,K13 .r9 (by decide),K12 .r9 (by decide),R11_r9])
  have run14 := prepend ha H14 (loaded ha H14) (op := i68) rfl (by decide) E15
    rfl rfl rfl (items := []) rfl run15
  have run13 := prepend ha H13 (loaded ha H13) (op := i64) rfl (by decide) E14
    rfl rfl rfl (items := []) rfl run14
  have run12 := prepend ha H12 (loaded ha H12) (op := i60) rfl (by decide) E13
    rfl rfl rfl (items := []) rfl run13
  have run11 := prepend ha H11 (loaded ha H11) (op := i57) rfl (by decide) E12
    rfl rfl rfl (items := []) rfl run12
  exact run11

private theorem checkEndTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : a.mid < 2^32) (test : a.size < a.mid+228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p5) vout (checkEnd .amd ++ tail) := by
  intro s15 H15 R15_rdi R15_rsi R15_rdx R15_rcx R15_rax R15_r9
  obtain ⟨s16,E16⟩ : ∃ b, b = step i74 s15 := ⟨_,rfl⟩
  obtain ⟨H16,D16,K16⟩ := i74Write H15 E16
  have R16_r10 : s16.regs.get .r10 = addr (a.mid) := by
    rw [D16,R15_r9] <;> rfl
  obtain ⟨s17,E17⟩ : ∃ b, b = step i77 s16 := ⟨_,rfl⟩
  obtain ⟨H17,D17,K17⟩ := i77Write H16 E17
  have R17_r10 : s17.regs.get .r10 = addr (a.mid+(228)) := by
    rw [D17,R16_r10,show (228 : Val) = addr 228 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s18,E18⟩ : ∃ b, b = step i84 s17 := ⟨_,rfl⟩
  obtain ⟨H18,D18,K18⟩ := i84Write H17 E18
  have C18 : s18.flags = Flags.sub .q (addr (a.mid+(228))) (addr (a.size)) s17.flags := by
    rw [D18,R17_r10,K17 .rax (by decide),K16 .rax (by decide),R15_rax] <;> rfl
  obtain ⟨s19,E19⟩ : ∃ b, b = step i87 s18 := ⟨_,rfl⟩
  have small := he.small
  have B18 : Cc.eval .a s18.flags = true := by
    rw [C18,above]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid+(228)) < 2^64), addrVal (by omega : (a.size) < 2^64)] <;> omega
  obtain ⟨H19,K19,Q19⟩ := jump87 ha H18 E19 true B18
  have run19 := rest s19 H19
    (by rw [K19,K18,K17 .rcx (by decide),K16 .rcx (by decide),R15_rcx])
  have run18 := prepend ha H18 (loaded ha H18) (op := i87) rfl (by decide) E19
    rfl rfl rfl (items := []) rfl run19
  have run17 := prepend ha H17 (loaded ha H17) (op := i84) rfl (by decide) E18
    rfl rfl rfl (items := []) rfl run18
  have run16 := prepend ha H16 (loaded ha H16) (op := i77) rfl (by decide) E17
    rfl rfl rfl (items := []) rfl run17
  have run15 := prepend ha H15 (loaded ha H15) (op := i74) rfl (by decide) E16
    rfl rfl rfl (items := []) rfl run16
  exact run15

private theorem checkEndTo6 (ha : admitted e m a) (he : Entry m a)
    (h0 : a.mid < 2^32) (test : ¬(a.size < a.mid+228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p6) vout tail) :
    (W e m a) (.p5) vout (checkEnd .amd ++ tail) := by
  intro s15 H15 R15_rdi R15_rsi R15_rdx R15_rcx R15_rax R15_r9
  obtain ⟨s16,E16⟩ : ∃ b, b = step i74 s15 := ⟨_,rfl⟩
  obtain ⟨H16,D16,K16⟩ := i74Write H15 E16
  have R16_r10 : s16.regs.get .r10 = addr (a.mid) := by
    rw [D16,R15_r9] <;> rfl
  obtain ⟨s17,E17⟩ : ∃ b, b = step i77 s16 := ⟨_,rfl⟩
  obtain ⟨H17,D17,K17⟩ := i77Write H16 E17
  have R17_r10 : s17.regs.get .r10 = addr (a.mid+(228)) := by
    rw [D17,R16_r10,show (228 : Val) = addr 228 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s18,E18⟩ : ∃ b, b = step i84 s17 := ⟨_,rfl⟩
  obtain ⟨H18,D18,K18⟩ := i84Write H17 E18
  have C18 : s18.flags = Flags.sub .q (addr (a.mid+(228))) (addr (a.size)) s17.flags := by
    rw [D18,R17_r10,K17 .rax (by decide),K16 .rax (by decide),R15_rax] <;> rfl
  obtain ⟨s19,E19⟩ : ∃ b, b = step i87 s18 := ⟨_,rfl⟩
  have small := he.small
  have B18 : Cc.eval .a s18.flags = false := by
    rw [C18,above]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid+(228)) < 2^64), addrVal (by omega : (a.size) < 2^64)] <;> omega
  obtain ⟨H19,K19,Q19⟩ := jump87 ha H18 E19 false B18
  have run19 := rest s19 H19
    (by rw [K19,K18,K17 .rdi (by decide),K16 .rdi (by decide),R15_rdi])
    (by rw [K19,K18,K17 .rsi (by decide),K16 .rsi (by decide),R15_rsi])
    (by rw [K19,K18,K17 .rdx (by decide),K16 .rdx (by decide),R15_rdx])
    (by rw [K19,K18,K17 .rcx (by decide),K16 .rcx (by decide),R15_rcx])
    (by rw [K19,K18,K17 .r9 (by decide),K16 .r9 (by decide),R15_r9])
    (by rw [K19,K18,R17_r10])
  have run18 := prepend ha H18 (loaded ha H18) (op := i87) rfl (by decide) E19
    rfl rfl rfl (items := []) rfl run19
  have run17 := prepend ha H17 (loaded ha H17) (op := i84) rfl (by decide) E18
    rfl rfl rfl (items := []) rfl run18
  have run16 := prepend ha H16 (loaded ha H16) (op := i77) rfl (by decide) E17
    rfl rfl rfl (items := []) rfl run17
  have run15 := prepend ha H15 (loaded ha H15) (op := i74) rfl (by decide) E16
    rfl rfl rfl (items := []) rfl run16
  exact run15

private theorem checkInnerTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : a.inside1 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p6) vout (checkInner .amd ++ tail) := by
  intro s19 H19 R19_rdi R19_rsi R19_rdx R19_rcx R19_r9 R19_r10
  obtain ⟨s20,E20⟩ : ∃ b, b = step i93 s19 := ⟨_,rfl⟩
  obtain ⟨H20,D20,K20⟩ := i93Write H19 E20
  have loc20 : s19.regs.get .rdi + addr 8 = addr (a.bytes+8) := by
    rw [R19_rdi,← BitVec.ofNat_add] <;> rfl
  have obs20 : accessOf i93 s19 = [⟨false,addr (a.bytes+8),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc20
  have fit20 : Fits (a.bytes+8) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    unfold outer at h0;omega
  have R20_r11 : s20.regs.get .r11 = addr (a.inside1) := by
    rw [D20,loc20,shortRead ha H19 _ _ fit20,(he.inner h0).1] <;> rfl
  obtain ⟨s21,E21⟩ : ∃ b, b = step i97 s20 := ⟨_,rfl⟩
  obtain ⟨H21,D21,K21⟩ := i97Write H20 E21
  have C21 : s21.flags = Flags.sub .q (addr (a.inside1)) (addr (228)) s20.flags := by
    rw [D21,R20_r11] <;> rfl
  obtain ⟨s22,E22⟩ : ∃ b, b = step i104 s21 := ⟨_,rfl⟩
  have small := u32At_lt m (a.bytes+8)
  rw [(he.inner h0).1] at small
  have B21 : Cc.eval .ne s21.flags = true := by
    rw [C21,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside1) < 2^64), addrVal (by omega : (228) < 2^64)] <;> omega
  obtain ⟨H22,K22,Q22⟩ := jump104 ha H21 E22 true B21
  have run22 := rest s22 H22
    (by rw [K22,K21,K20 .rcx (by decide),R19_rcx])
  have run21 := prepend ha H21 (loaded ha H21) (op := i104) rfl (by decide) E22
    rfl rfl rfl (items := []) rfl run22
  have run20 := prepend ha H20 (loaded ha H20) (op := i97) rfl (by decide) E21
    rfl rfl rfl (items := []) rfl run21
  have run19 := prepend ha H19 (loaded ha H19) (op := i93) rfl (by decide) E20
    rfl rfl rfl obs20 run20
  exact run19

private theorem checkInnerTo7 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : ¬(a.inside1 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p7) vout tail) :
    (W e m a) (.p6) vout (checkInner .amd ++ tail) := by
  intro s19 H19 R19_rdi R19_rsi R19_rdx R19_rcx R19_r9 R19_r10
  obtain ⟨s20,E20⟩ : ∃ b, b = step i93 s19 := ⟨_,rfl⟩
  obtain ⟨H20,D20,K20⟩ := i93Write H19 E20
  have loc20 : s19.regs.get .rdi + addr 8 = addr (a.bytes+8) := by
    rw [R19_rdi,← BitVec.ofNat_add] <;> rfl
  have obs20 : accessOf i93 s19 = [⟨false,addr (a.bytes+8),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc20
  have fit20 : Fits (a.bytes+8) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    unfold outer at h0;omega
  have R20_r11 : s20.regs.get .r11 = addr (a.inside1) := by
    rw [D20,loc20,shortRead ha H19 _ _ fit20,(he.inner h0).1] <;> rfl
  obtain ⟨s21,E21⟩ : ∃ b, b = step i97 s20 := ⟨_,rfl⟩
  obtain ⟨H21,D21,K21⟩ := i97Write H20 E21
  have C21 : s21.flags = Flags.sub .q (addr (a.inside1)) (addr (228)) s20.flags := by
    rw [D21,R20_r11] <;> rfl
  obtain ⟨s22,E22⟩ : ∃ b, b = step i104 s21 := ⟨_,rfl⟩
  have small := u32At_lt m (a.bytes+8)
  rw [(he.inner h0).1] at small
  have B21 : Cc.eval .ne s21.flags = false := by
    rw [C21,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside1) < 2^64), addrVal (by omega : (228) < 2^64)] <;> omega
  obtain ⟨H22,K22,Q22⟩ := jump104 ha H21 E22 false B21
  have run22 := rest s22 H22
    (by rw [K22,K21,K20 .rdi (by decide),R19_rdi])
    (by rw [K22,K21,K20 .rsi (by decide),R19_rsi])
    (by rw [K22,K21,K20 .rdx (by decide),R19_rdx])
    (by rw [K22,K21,K20 .rcx (by decide),R19_rcx])
    (by rw [K22,K21,K20 .r9 (by decide),R19_r9])
    (by rw [K22,K21,K20 .r10 (by decide),R19_r10])
  have run21 := prepend ha H21 (loaded ha H21) (op := i104) rfl (by decide) E22
    rfl rfl rfl (items := []) rfl run22
  have run20 := prepend ha H20 (loaded ha H20) (op := i97) rfl (by decide) E21
    rfl rfl rfl (items := []) rfl run21
  have run19 := prepend ha H19 (loaded ha H19) (op := i93) rfl (by decide) E20
    rfl rfl rfl obs20 run20
  exact run19

private theorem checkSecondTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : a.inside2 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p7) vout (checkSecond a .amd ++ tail) := by
  intro s22 H22 R22_rdi R22_rsi R22_rdx R22_rcx R22_r9 R22_r10
  obtain ⟨s23,E23⟩ : ∃ b, b = step i106 s22 := ⟨_,rfl⟩
  obtain ⟨H23,D23,K23⟩ := i106Write H22 E23
  have loc23 : s22.regs.get .rdi + s22.regs.get .r9 = addr (a.bytes+a.mid) := by
    rw [R22_rdi,R22_r9,← BitVec.ofNat_add] <;> rfl
  have obs23 : accessOf i106 s22 = [⟨false,addr (a.bytes+a.mid),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc23
  have fit23 : Fits (a.bytes+a.mid) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    unfold outer at h0;omega
  have R23_r11 : s23.regs.get .r11 = addr (a.inside2) := by
    rw [D23,loc23,shortRead ha H22 _ _ fit23,(he.inner h0).2] <;> rfl
  obtain ⟨s24,E24⟩ : ∃ b, b = step i110 s23 := ⟨_,rfl⟩
  obtain ⟨H24,D24,K24⟩ := i110Write H23 E24
  have C24 : s24.flags = Flags.sub .q (addr (a.inside2)) (addr (228)) s23.flags := by
    rw [D24,R23_r11] <;> rfl
  obtain ⟨s25,E25⟩ : ∃ b, b = step i117 s24 := ⟨_,rfl⟩
  have small := u32At_lt m (a.bytes+a.mid)
  rw [(he.inner h0).2] at small
  have B24 : Cc.eval .ne s24.flags = true := by
    rw [C24,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside2) < 2^64), addrVal (by omega : (228) < 2^64)] <;> omega
  obtain ⟨H25,K25,Q25⟩ := jump117 ha H24 E25 true B24
  have run25 := rest s25 H25
    (by rw [K25,K24,K23 .rcx (by decide),R22_rcx])
  have run24 := prepend ha H24 (loaded ha H24) (op := i117) rfl (by decide) E25
    rfl rfl rfl (items := []) rfl run25
  have run23 := prepend ha H23 (loaded ha H23) (op := i110) rfl (by decide) E24
    rfl rfl rfl (items := []) rfl run24
  have run22 := prepend ha H22 (loaded ha H22) (op := i106) rfl (by decide) E23
    rfl rfl rfl obs23 run23
  exact run22

private theorem checkSecondTo8 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : ¬(a.inside2 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p8) vout tail) :
    (W e m a) (.p7) vout (checkSecond a .amd ++ tail) := by
  intro s22 H22 R22_rdi R22_rsi R22_rdx R22_rcx R22_r9 R22_r10
  obtain ⟨s23,E23⟩ : ∃ b, b = step i106 s22 := ⟨_,rfl⟩
  obtain ⟨H23,D23,K23⟩ := i106Write H22 E23
  have loc23 : s22.regs.get .rdi + s22.regs.get .r9 = addr (a.bytes+a.mid) := by
    rw [R22_rdi,R22_r9,← BitVec.ofNat_add] <;> rfl
  have obs23 : accessOf i106 s22 = [⟨false,addr (a.bytes+a.mid),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc23
  have fit23 : Fits (a.bytes+a.mid) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    unfold outer at h0;omega
  have R23_r11 : s23.regs.get .r11 = addr (a.inside2) := by
    rw [D23,loc23,shortRead ha H22 _ _ fit23,(he.inner h0).2] <;> rfl
  obtain ⟨s24,E24⟩ : ∃ b, b = step i110 s23 := ⟨_,rfl⟩
  obtain ⟨H24,D24,K24⟩ := i110Write H23 E24
  have C24 : s24.flags = Flags.sub .q (addr (a.inside2)) (addr (228)) s23.flags := by
    rw [D24,R23_r11] <;> rfl
  obtain ⟨s25,E25⟩ : ∃ b, b = step i117 s24 := ⟨_,rfl⟩
  have small := u32At_lt m (a.bytes+a.mid)
  rw [(he.inner h0).2] at small
  have B24 : Cc.eval .ne s24.flags = false := by
    rw [C24,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside2) < 2^64), addrVal (by omega : (228) < 2^64)] <;> omega
  obtain ⟨H25,K25,Q25⟩ := jump117 ha H24 E25 false B24
  have run25 := rest s25 H25
    (by rw [K25,K24,K23 .rdi (by decide),R22_rdi])
    (by rw [K25,K24,K23 .rsi (by decide),R22_rsi])
    (by rw [K25,K24,K23 .rdx (by decide),R22_rdx])
    (by rw [K25,K24,K23 .rcx (by decide),R22_rcx])
    (by rw [K25,K24,K23 .r9 (by decide),R22_r9])
    (by rw [K25,K24,K23 .r10 (by decide),R22_r10])
  have run24 := prepend ha H24 (loaded ha H24) (op := i117) rfl (by decide) E25
    rfl rfl rfl (items := []) rfl run25
  have run23 := prepend ha H23 (loaded ha H23) (op := i110) rfl (by decide) E24
    rfl rfl rfl (items := []) rfl run24
  have run22 := prepend ha H22 (loaded ha H22) (op := i106) rfl (by decide) E23
    rfl rfl rfl obs23 run23
  exact run22

private theorem setStartTo9 (ha : admitted e m a) (_he : Entry m a)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 236 (a.mid+228)) vout tail) :
    (W e m a) (.p8) vout (setStart .amd ++ tail) := by
  intro s25 H25 R25_rdi R25_rsi R25_rdx R25_rcx R25_r9 R25_r10
  obtain ⟨s26,E26⟩ : ∃ b, b = step i119 s25 := ⟨_,rfl⟩
  obtain ⟨H26,D26,K26⟩ := i119Write H25 E26
  have R26_r8 : s26.regs.get .r8 = addr (236) := by
    rw [D26] <;> rfl
  obtain ⟨s27,E27⟩ : ∃ b, b = step i125 s26 := ⟨_,rfl⟩
  obtain ⟨H27,D27,K27⟩ := i125Write H26 E27
  have R27_r9 : s27.regs.get .r9 = addr (a.mid+228) := by
    rw [D27,K26 .r10 (by decide),R25_r10] <;> rfl
  have run27 := rest s27 H27
    (by rw [K27 .rdi (by decide),K26 .rdi (by decide),R25_rdi])
    (by rw [K27 .rsi (by decide),K26 .rsi (by decide),R25_rsi])
    (by rw [K27 .rdx (by decide),K26 .rdx (by decide),R25_rdx])
    (by rw [K27 .rcx (by decide),K26 .rcx (by decide),R25_rcx])
    (by rw [K27 .r8 (by decide),R26_r8])
    R27_r9
  have run26 := prepend ha H26 (loaded ha H26) (op := i125) rfl (by decide) E27
    rfl rfl rfl (items := []) rfl run27
  have run25 := prepend ha H25 (loaded ha H25) (op := i119) rfl (by decide) E26
    rfl rfl rfl (items := []) rfl run26
  exact run25

private theorem leftEndTo21 (ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : a.mid ≤ i)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p9 i j) vout (leftEnd .amd ++ tail) := by
  intro s27 H27 R27_rdi R27_rsi R27_rdx R27_rcx R27_r8 R27_r9
  obtain ⟨s28,E28⟩ : ∃ b, b = step i128 s27 := ⟨_,rfl⟩
  obtain ⟨H28,D28,K28⟩ := i128Write H27 E28
  have loc28 : s27.regs.get .rdi + addr 4 = addr (a.bytes+4) := by
    rw [R27_rdi,← BitVec.ofNat_add] <;> rfl
  have obs28 : accessOf i128 s27 = [⟨false,addr (a.bytes+4),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i128,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc28
  have fit28 : Fits (a.bytes+4) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R28_r11 : s28.regs.get .r11 = addr (a.mid) := by
    rw [D28,loc28,shortRead ha H27 _ _ fit28,(he.offsets h0).2] <;> rfl
  obtain ⟨s29,E29⟩ : ∃ b, b = step i132 s28 := ⟨_,rfl⟩
  obtain ⟨H29,D29,K29⟩ := i132Write H28 E29
  have C29 : s29.flags = Flags.sub .q (addr (i)) (addr (a.mid)) s28.flags := by
    rw [D29,K28 .r8 (by decide),R27_r8,R28_r11] <;> rfl
  obtain ⟨s30,E30⟩ : ∃ b, b = step i135 s29 := ⟨_,rfl⟩
  have B29 : Cc.eval .ae s29.flags = true := by
    rw [C29,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (i) < 2^64), addrVal (by omega : (a.mid) < 2^64)] <;> omega
  obtain ⟨H30,K30,Q30⟩ := jump135 ha H29 E30 true B29
  have run30 := rest s30 H30
    (by rw [K30,K29,K28 .rcx (by decide),R27_rcx])
  have run29 := prepend ha H29 (loaded ha H29) (op := i135) rfl (by decide) E30
    rfl rfl rfl (items := []) rfl run30
  have run28 := prepend ha H28 (loaded ha H28) (op := i132) rfl (by decide) E29
    rfl rfl rfl (items := []) rfl run29
  have run27 := prepend ha H27 (loaded ha H27) (op := i128) rfl (by decide) E28
    rfl rfl rfl obs28 run28
  exact run27

private theorem leftEndTo10 (ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : ¬(a.mid ≤ i))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p10 i j) vout tail) :
    (W e m a) (.p9 i j) vout (leftEnd .amd ++ tail) := by
  intro s27 H27 R27_rdi R27_rsi R27_rdx R27_rcx R27_r8 R27_r9
  obtain ⟨s28,E28⟩ : ∃ b, b = step i128 s27 := ⟨_,rfl⟩
  obtain ⟨H28,D28,K28⟩ := i128Write H27 E28
  have loc28 : s27.regs.get .rdi + addr 4 = addr (a.bytes+4) := by
    rw [R27_rdi,← BitVec.ofNat_add] <;> rfl
  have obs28 : accessOf i128 s27 = [⟨false,addr (a.bytes+4),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i128,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc28
  have fit28 : Fits (a.bytes+4) 4 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R28_r11 : s28.regs.get .r11 = addr (a.mid) := by
    rw [D28,loc28,shortRead ha H27 _ _ fit28,(he.offsets h0).2] <;> rfl
  obtain ⟨s29,E29⟩ : ∃ b, b = step i132 s28 := ⟨_,rfl⟩
  obtain ⟨H29,D29,K29⟩ := i132Write H28 E29
  have C29 : s29.flags = Flags.sub .q (addr (i)) (addr (a.mid)) s28.flags := by
    rw [D29,K28 .r8 (by decide),R27_r8,R28_r11] <;> rfl
  obtain ⟨s30,E30⟩ : ∃ b, b = step i135 s29 := ⟨_,rfl⟩
  have B29 : Cc.eval .ae s29.flags = false := by
    rw [C29,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (i) < 2^64), addrVal (by omega : (a.mid) < 2^64)] <;> omega
  obtain ⟨H30,K30,Q30⟩ := jump135 ha H29 E30 false B29
  have run30 := rest s30 H30
    (by rw [K30,K29,K28 .rdi (by decide),R27_rdi])
    (by rw [K30,K29,K28 .rsi (by decide),R27_rsi])
    (by rw [K30,K29,K28 .rdx (by decide),R27_rdx])
    (by rw [K30,K29,K28 .rcx (by decide),R27_rcx])
    (by rw [K30,K29,K28 .r8 (by decide),R27_r8])
    (by rw [K30,K29,K28 .r9 (by decide),R27_r9])
  have run29 := prepend ha H29 (loaded ha H29) (op := i135) rfl (by decide) E30
    rfl rfl rfl (items := []) rfl run30
  have run28 := prepend ha H28 (loaded ha H28) (op := i132) rfl (by decide) E29
    rfl rfl rfl (items := []) rfl run29
  have run27 := prepend ha H27 (loaded ha H27) (op := i128) rfl (by decide) E28
    rfl rfl rfl obs28 run28
  exact run27

private theorem rightEndTo21 (ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : j < 2^64) (test : a.size ≤ j)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p10 i j) vout (rightEnd .amd ++ tail) := by
  intro s30 H30 R30_rdi R30_rsi R30_rdx R30_rcx R30_r8 R30_r9
  obtain ⟨s31,E31⟩ : ∃ b, b = step i137 s30 := ⟨_,rfl⟩
  obtain ⟨H31,D31,K31⟩ := i137Write H30 E31
  have loc31 : s30.regs.get .rsi = addr (a.lengths) := by
    rw [R30_rsi] <;> rfl
  have obs31 : accessOf i137 s30 = [⟨false,addr (a.lengths),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i137,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc31
  have fit31 : Fits (a.lengths) 8 := by
    have hf := he.lengthsFit
    unfold Fits at hf ⊢
    omega
  have R31_r11 : s31.regs.get .r11 = addr (a.size) := by
    rw [D31,loc31,H30.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit31,he.sizeEq] <;> rfl
  obtain ⟨s32,E32⟩ : ∃ b, b = step i140 s31 := ⟨_,rfl⟩
  obtain ⟨H32,D32,K32⟩ := i140Write H31 E32
  have C32 : s32.flags = Flags.sub .q (addr (j)) (addr (a.size)) s31.flags := by
    rw [D32,K31 .r9 (by decide),R30_r9,R31_r11] <;> rfl
  obtain ⟨s33,E33⟩ : ∃ b, b = step i143 s32 := ⟨_,rfl⟩
  have small := he.small
  have B32 : Cc.eval .ae s32.flags = true := by
    rw [C32,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (j) < 2^64), addrVal (by omega : (a.size) < 2^64)] <;> omega
  obtain ⟨H33,K33,Q33⟩ := jump143 ha H32 E33 true B32
  have run33 := rest s33 H33
    (by rw [K33,K32,K31 .rcx (by decide),R30_rcx])
  have run32 := prepend ha H32 (loaded ha H32) (op := i143) rfl (by decide) E33
    rfl rfl rfl (items := []) rfl run33
  have run31 := prepend ha H31 (loaded ha H31) (op := i140) rfl (by decide) E32
    rfl rfl rfl (items := []) rfl run32
  have run30 := prepend ha H30 (loaded ha H30) (op := i137) rfl (by decide) E31
    rfl rfl rfl obs31 run31
  exact run30

private theorem rightEndTo11 (ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : j < 2^64) (test : ¬(a.size ≤ j))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p11 i j) vout tail) :
    (W e m a) (.p10 i j) vout (rightEnd .amd ++ tail) := by
  intro s30 H30 R30_rdi R30_rsi R30_rdx R30_rcx R30_r8 R30_r9
  obtain ⟨s31,E31⟩ : ∃ b, b = step i137 s30 := ⟨_,rfl⟩
  obtain ⟨H31,D31,K31⟩ := i137Write H30 E31
  have loc31 : s30.regs.get .rsi = addr (a.lengths) := by
    rw [R30_rsi] <;> rfl
  have obs31 : accessOf i137 s30 = [⟨false,addr (a.lengths),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i137,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc31
  have fit31 : Fits (a.lengths) 8 := by
    have hf := he.lengthsFit
    unfold Fits at hf ⊢
    omega
  have R31_r11 : s31.regs.get .r11 = addr (a.size) := by
    rw [D31,loc31,H30.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit31,he.sizeEq] <;> rfl
  obtain ⟨s32,E32⟩ : ∃ b, b = step i140 s31 := ⟨_,rfl⟩
  obtain ⟨H32,D32,K32⟩ := i140Write H31 E32
  have C32 : s32.flags = Flags.sub .q (addr (j)) (addr (a.size)) s31.flags := by
    rw [D32,K31 .r9 (by decide),R30_r9,R31_r11] <;> rfl
  obtain ⟨s33,E33⟩ : ∃ b, b = step i143 s32 := ⟨_,rfl⟩
  have small := he.small
  have B32 : Cc.eval .ae s32.flags = false := by
    rw [C32,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (j) < 2^64), addrVal (by omega : (a.size) < 2^64)] <;> omega
  obtain ⟨H33,K33,Q33⟩ := jump143 ha H32 E33 false B32
  have run33 := rest s33 H33
    (by rw [K33,K32,K31 .rdi (by decide),R30_rdi])
    (by rw [K33,K32,K31 .rsi (by decide),R30_rsi])
    (by rw [K33,K32,K31 .rdx (by decide),R30_rdx])
    (by rw [K33,K32,K31 .rcx (by decide),R30_rcx])
    (by rw [K33,K32,K31 .r8 (by decide),R30_r8])
    (by rw [K33,K32,K31 .r9 (by decide),R30_r9])
  have run32 := prepend ha H32 (loaded ha H32) (op := i143) rfl (by decide) E33
    rfl rfl rfl (items := []) rfl run33
  have run31 := prepend ha H31 (loaded ha H31) (op := i140) rfl (by decide) E32
    rfl rfl rfl (items := []) rfl run32
  have run30 := prepend ha H30 (loaded ha H30) (op := i137) rfl (by decide) E31
    rfl rfl rfl obs31 run31
  exact run30

private theorem loadPairTo19 (ha : admitted e m a) (he : Entry m a) {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (_h2 : i % 8 = 4) (_h3 : j % 8 = 0) (h4 : u64At m (a.bytes+i) = x) (h5 : u64At m (a.bytes+j) = y) (test : x < y)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p19 i j) vout tail) :
    (W e m a) (.p11 i j) vout (loadPair i j .amd ++ tail) := by
  intro s33 H33 R33_rdi R33_rsi R33_rdx R33_rcx R33_r8 R33_r9
  obtain ⟨s34,E34⟩ : ∃ b, b = step i145 s33 := ⟨_,rfl⟩
  obtain ⟨H34,D34,K34⟩ := i145Write H33 E34
  have loc34 : s33.regs.get .rdi + s33.regs.get .r8 = addr (a.bytes+i) := by
    rw [R33_rdi,R33_r8,← BitVec.ofNat_add] <;> rfl
  have obs34 : accessOf i145 s33 = [⟨false,addr (a.bytes+i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc34
  have fit34 : Fits (a.bytes+i) 8 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R34_rax : s34.regs.get .rax = addr (x) := by
    rw [D34,loc34,H33.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit34,h4] <;> rfl
  obtain ⟨s35,E35⟩ : ∃ b, b = step i149 s34 := ⟨_,rfl⟩
  obtain ⟨H35,D35,K35⟩ := i149Write H34 E35
  have loc35 : s34.regs.get .rdi + s34.regs.get .r9 = addr (a.bytes+j) := by
    rw [K34 .rdi (by decide),R33_rdi,K34 .r9 (by decide),R33_r9,← BitVec.ofNat_add] <;> rfl
  have obs35 : accessOf i149 s34 = [⟨false,addr (a.bytes+j),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i149,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc35
  have fit35 : Fits (a.bytes+j) 8 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R35_r10 : s35.regs.get .r10 = addr (y) := by
    rw [D35,loc35,H34.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit35,h5] <;> rfl
  obtain ⟨s36,E36⟩ : ∃ b, b = step i153 s35 := ⟨_,rfl⟩
  obtain ⟨H36,D36,K36⟩ := i153Write H35 E36
  have C36 : s36.flags = Flags.sub .q (addr (x)) (addr (y)) s35.flags := by
    rw [D36,K35 .rax (by decide),R34_rax,R35_r10] <;> rfl
  obtain ⟨s37,E37⟩ : ∃ b, b = step i156 s36 := ⟨_,rfl⟩
  have sx := SeenSize.u64At_lt m (a.bytes+i)
  have sy := SeenSize.u64At_lt m (a.bytes+j)
  rw [h4] at sx
  rw [h5] at sy
  have B36 : Cc.eval .b s36.flags = true := by
    rw [C36,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)] <;> omega
  obtain ⟨H37,K37,Q37⟩ := jump156 ha H36 E37 true B36
  have run37 := rest s37 H37
    (by rw [K37,K36,K35 .rdi (by decide),K34 .rdi (by decide),R33_rdi])
    (by rw [K37,K36,K35 .rsi (by decide),K34 .rsi (by decide),R33_rsi])
    (by rw [K37,K36,K35 .rdx (by decide),K34 .rdx (by decide),R33_rdx])
    (by rw [K37,K36,K35 .rcx (by decide),K34 .rcx (by decide),R33_rcx])
    (by rw [K37,K36,K35 .r8 (by decide),K34 .r8 (by decide),R33_r8])
    (by rw [K37,K36,K35 .r9 (by decide),K34 .r9 (by decide),R33_r9])
  have run36 := prepend ha H36 (loaded ha H36) (op := i156) rfl (by decide) E37
    rfl rfl rfl (items := []) rfl run37
  have run35 := prepend ha H35 (loaded ha H35) (op := i153) rfl (by decide) E36
    rfl rfl rfl (items := []) rfl run36
  have run34 := prepend ha H34 (loaded ha H34) (op := i149) rfl (by decide) E35
    rfl rfl rfl obs35 run35
  have run33 := prepend ha H33 (loaded ha H33) (op := i145) rfl (by decide) E34
    rfl rfl rfl obs34 run34
  exact run33

private theorem loadPairTo12 (ha : admitted e m a) (he : Entry m a) {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (_h2 : i % 8 = 4) (_h3 : j % 8 = 0) (h4 : u64At m (a.bytes+i) = x) (h5 : u64At m (a.bytes+j) = y) (test : ¬(x < y))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p12 i j x y) vout tail) :
    (W e m a) (.p11 i j) vout (loadPair i j .amd ++ tail) := by
  intro s33 H33 R33_rdi R33_rsi R33_rdx R33_rcx R33_r8 R33_r9
  obtain ⟨s34,E34⟩ : ∃ b, b = step i145 s33 := ⟨_,rfl⟩
  obtain ⟨H34,D34,K34⟩ := i145Write H33 E34
  have loc34 : s33.regs.get .rdi + s33.regs.get .r8 = addr (a.bytes+i) := by
    rw [R33_rdi,R33_r8,← BitVec.ofNat_add] <;> rfl
  have obs34 : accessOf i145 s33 = [⟨false,addr (a.bytes+i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc34
  have fit34 : Fits (a.bytes+i) 8 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R34_rax : s34.regs.get .rax = addr (x) := by
    rw [D34,loc34,H33.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit34,h4] <;> rfl
  obtain ⟨s35,E35⟩ : ∃ b, b = step i149 s34 := ⟨_,rfl⟩
  obtain ⟨H35,D35,K35⟩ := i149Write H34 E35
  have loc35 : s34.regs.get .rdi + s34.regs.get .r9 = addr (a.bytes+j) := by
    rw [K34 .rdi (by decide),R33_rdi,K34 .r9 (by decide),R33_r9,← BitVec.ofNat_add] <;> rfl
  have obs35 : accessOf i149 s34 = [⟨false,addr (a.bytes+j),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i149,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc35
  have fit35 : Fits (a.bytes+j) 8 := by
    have hf := he.bytesFit
    unfold Fits at hf ⊢
    omega
  have R35_r10 : s35.regs.get .r10 = addr (y) := by
    rw [D35,loc35,H34.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit35,h5] <;> rfl
  obtain ⟨s36,E36⟩ : ∃ b, b = step i153 s35 := ⟨_,rfl⟩
  obtain ⟨H36,D36,K36⟩ := i153Write H35 E36
  have C36 : s36.flags = Flags.sub .q (addr (x)) (addr (y)) s35.flags := by
    rw [D36,K35 .rax (by decide),R34_rax,R35_r10] <;> rfl
  obtain ⟨s37,E37⟩ : ∃ b, b = step i156 s36 := ⟨_,rfl⟩
  have sx := SeenSize.u64At_lt m (a.bytes+i)
  have sy := SeenSize.u64At_lt m (a.bytes+j)
  rw [h4] at sx
  rw [h5] at sy
  have B36 : Cc.eval .b s36.flags = false := by
    rw [C36,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)] <;> omega
  have carry : Cc.eval .a s36.flags = decide (y < x) := by
    rw [C36,above]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)] <;> omega
  obtain ⟨H37,K37,Q37⟩ := jump156 ha H36 E37 false B36
  have C : Cc.eval .a s37.flags = decide (y < x) := Q37.symm ▸ carry
  have run37 := rest s37 H37
    (by rw [K37,K36,K35 .rdi (by decide),K34 .rdi (by decide),R33_rdi])
    (by rw [K37,K36,K35 .rsi (by decide),K34 .rsi (by decide),R33_rsi])
    (by rw [K37,K36,K35 .rdx (by decide),K34 .rdx (by decide),R33_rdx])
    (by rw [K37,K36,K35 .rcx (by decide),K34 .rcx (by decide),R33_rcx])
    (by rw [K37,K36,K35 .r8 (by decide),K34 .r8 (by decide),R33_r8])
    (by rw [K37,K36,K35 .r9 (by decide),K34 .r9 (by decide),R33_r9])
    (by rw [K37,K36,K35 .rax (by decide),R34_rax]) C
  have run36 := prepend ha H36 (loaded ha H36) (op := i156) rfl (by decide) E37
    rfl rfl rfl (items := []) rfl run37
  have run35 := prepend ha H35 (loaded ha H35) (op := i153) rfl (by decide) E36
    rfl rfl rfl (items := []) rfl run36
  have run34 := prepend ha H34 (loaded ha H34) (op := i149) rfl (by decide) E35
    rfl rfl rfl obs35 run35
  have run33 := prepend ha H33 (loaded ha H33) (op := i145) rfl (by decide) E34
    rfl rfl rfl obs34 run34
  exact run33

private theorem compareGreaterTo20 (ha : admitted e m a) (_he : Entry m a) {i j x y : Nat}
    (_h0 : x < 2^64) (_h1 : y < 2^64) (test : y < x)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p20 i j) vout tail) :
    (W e m a) (.p12 i j x y) vout (compareGreater .amd ++ tail) := by
  intro s37 H37 R37_rdi R37_rsi R37_rdx R37_rcx R37_r8 R37_r9 R37_rax C
  obtain ⟨s38,E38⟩ : ∃ b, b = step i158 s37 := ⟨_,rfl⟩
  have B37 : Cc.eval .a s37.flags = true := by
    rw [C]
    simp [test]
  obtain ⟨H38,K38,Q38⟩ := jump158 ha H37 E38 true B37
  have run38 := rest s38 H38
    (by rw [K38,R37_rdi])
    (by rw [K38,R37_rsi])
    (by rw [K38,R37_rdx])
    (by rw [K38,R37_rcx])
    (by rw [K38,R37_r8])
    (by rw [K38,R37_r9])
  have run37 := prepend ha H37 (loaded ha H37) (op := i158) rfl (by decide) E38
    rfl rfl rfl (items := []) rfl run38
  exact run37

private theorem compareGreaterTo13 (ha : admitted e m a) (_he : Entry m a) {i j x y : Nat}
    (_h0 : x < 2^64) (_h1 : y < 2^64) (test : ¬(y < x))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p13 i j x) vout tail) :
    (W e m a) (.p12 i j x y) vout (compareGreater .amd ++ tail) := by
  intro s37 H37 R37_rdi R37_rsi R37_rdx R37_rcx R37_r8 R37_r9 R37_rax C
  obtain ⟨s38,E38⟩ : ∃ b, b = step i158 s37 := ⟨_,rfl⟩
  have B37 : Cc.eval .a s37.flags = false := by
    rw [C]
    simp [test]
  obtain ⟨H38,K38,Q38⟩ := jump158 ha H37 E38 false B37
  have run38 := rest s38 H38
    (by rw [K38,R37_rdi])
    (by rw [K38,R37_rsi])
    (by rw [K38,R37_rdx])
    (by rw [K38,R37_rcx])
    (by rw [K38,R37_r8])
    (by rw [K38,R37_r9])
    (by rw [K38,R37_rax])
  have run37 := prepend ha H37 (loaded ha H37) (op := i158) rfl (by decide) E38
    rfl rfl rfl (items := []) rfl run38
  exact run37

private theorem resetRecordsTo14 (ha : admitted e m a) (_he : Entry m a) {i j x : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p14 i j x 0) vout tail) :
    (W e m a) (.p13 i j x) vout (resetRecords .amd ++ tail) := by
  intro s38 H38 R38_rdi R38_rsi R38_rdx R38_rcx R38_r8 R38_r9 R38_rax
  obtain ⟨s39,E39⟩ : ∃ b, b = step i160 s38 := ⟨_,rfl⟩
  obtain ⟨H39,D39,K39⟩ := i160Write H38 E39
  have R39_r11 : s39.regs.get .r11 = addr (0) := by
    rw [D39] <;> rfl
  have run39 := rest s39 H39
    (by rw [K39 .rdi (by decide),R38_rdi])
    (by rw [K39 .rsi (by decide),R38_rsi])
    (by rw [K39 .rdx (by decide),R38_rdx])
    (by rw [K39 .rcx (by decide),R38_rcx])
    (by rw [K39 .r8 (by decide),R38_r8])
    (by rw [K39 .r9 (by decide),R38_r9])
    (by rw [K39 .rax (by decide),R38_rax])
    R39_r11
  have run38 := prepend ha H38 (loaded ha H38) (op := i160) rfl (by decide) E39
    rfl rfl rfl (items := []) rfl run39
  exact run38

private theorem recordEndTo22 (ha : admitted e m a) (he : Entry m a) {i j x p : Nat} (test : p = used a.draft)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p22) vout tail) :
    (W e m a) (.p14 i j x p) vout (recordEnd .amd ++ tail) := by
  intro s39 H39 R39_rdi R39_rsi R39_rdx R39_rcx R39_r8 R39_r9 R39_rax R39_r11
  obtain ⟨s40,E40⟩ : ∃ b, b = step i163 s39 := ⟨_,rfl⟩
  obtain ⟨H40,D40,K40⟩ := i163Write H39 E40
  have loc40 : s39.regs.get .rsi + addr 8 = addr (a.lengths+8) := by
    rw [R39_rsi,← BitVec.ofNat_add] <;> rfl
  have obs40 : accessOf i163 s39 = [⟨false,addr (a.lengths+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i163,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc40
  have fit40 : Fits (a.lengths+8) 8 := by
    have hf := he.lengthsFit
    unfold Fits at hf ⊢
    omega
  have R40_r10 : s40.regs.get .r10 = addr (used a.draft) := by
    rw [D40,loc40,H39.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit40,he.usedEq] <;> rfl
  obtain ⟨s41,E41⟩ : ∃ b, b = step i167 s40 := ⟨_,rfl⟩
  obtain ⟨H41,D41,K41⟩ := i167Write H40 E41
  have C41 : s41.flags = Flags.sub .q (addr (p)) (addr (used a.draft)) s40.flags := by
    rw [D41,K40 .r11 (by decide),R39_r11,R40_r10] <;> rfl
  obtain ⟨s42,E42⟩ : ∃ b, b = step i170 s41 := ⟨_,rfl⟩
  have small := he.draftSmall
  have B41 : Cc.eval .ae s41.flags = true := by
    rw [C41,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (p) < 2^64), addrVal (by omega : (used a.draft) < 2^64)] <;> omega
  obtain ⟨H42,K42,Q42⟩ := jump170 ha H41 E42 true B41
  have run42 := rest s42 H42
    (by rw [K42,K41,K40 .rcx (by decide),R39_rcx])
  have run41 := prepend ha H41 (loaded ha H41) (op := i170) rfl (by decide) E42
    rfl rfl rfl (items := []) rfl run42
  have run40 := prepend ha H40 (loaded ha H40) (op := i167) rfl (by decide) E41
    rfl rfl rfl (items := []) rfl run41
  have run39 := prepend ha H39 (loaded ha H39) (op := i163) rfl (by decide) E40
    rfl rfl rfl obs40 run40
  exact run39

private theorem recordEndTo15 (ha : admitted e m a) (he : Entry m a) {i j x p : Nat} (test : p < used a.draft)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p15 i j x p) vout tail) :
    (W e m a) (.p14 i j x p) vout (recordEnd .amd ++ tail) := by
  intro s39 H39 R39_rdi R39_rsi R39_rdx R39_rcx R39_r8 R39_r9 R39_rax R39_r11
  obtain ⟨s40,E40⟩ : ∃ b, b = step i163 s39 := ⟨_,rfl⟩
  obtain ⟨H40,D40,K40⟩ := i163Write H39 E40
  have loc40 : s39.regs.get .rsi + addr 8 = addr (a.lengths+8) := by
    rw [R39_rsi,← BitVec.ofNat_add] <;> rfl
  have obs40 : accessOf i163 s39 = [⟨false,addr (a.lengths+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i163,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc40
  have fit40 : Fits (a.lengths+8) 8 := by
    have hf := he.lengthsFit
    unfold Fits at hf ⊢
    omega
  have R40_r10 : s40.regs.get .r10 = addr (used a.draft) := by
    rw [D40,loc40,H39.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit40,he.usedEq] <;> rfl
  obtain ⟨s41,E41⟩ : ∃ b, b = step i167 s40 := ⟨_,rfl⟩
  obtain ⟨H41,D41,K41⟩ := i167Write H40 E41
  have C41 : s41.flags = Flags.sub .q (addr (p)) (addr (used a.draft)) s40.flags := by
    rw [D41,K40 .r11 (by decide),R39_r11,R40_r10] <;> rfl
  obtain ⟨s42,E42⟩ : ∃ b, b = step i170 s41 := ⟨_,rfl⟩
  have small := he.draftSmall
  have B41 : Cc.eval .ae s41.flags = false := by
    rw [C41,atLeast]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (p) < 2^64), addrVal (by omega : (used a.draft) < 2^64)] <;> omega
  obtain ⟨H42,K42,Q42⟩ := jump170 ha H41 E42 false B41
  have run42 := rest s42 H42
    (by rw [K42,K41,K40 .rdi (by decide),R39_rdi])
    (by rw [K42,K41,K40 .rsi (by decide),R39_rsi])
    (by rw [K42,K41,K40 .rdx (by decide),R39_rdx])
    (by rw [K42,K41,K40 .rcx (by decide),R39_rcx])
    (by rw [K42,K41,K40 .r8 (by decide),R39_r8])
    (by rw [K42,K41,K40 .r9 (by decide),R39_r9])
    (by rw [K42,K41,K40 .rax (by decide),R39_rax])
    (by rw [K42,K41,K40 .r11 (by decide),R39_r11])
  have run41 := prepend ha H41 (loaded ha H41) (op := i170) rfl (by decide) E42
    rfl rfl rfl (items := []) rfl run42
  have run40 := prepend ha H40 (loaded ha H40) (op := i167) rfl (by decide) E41
    rfl rfl rfl (items := []) rfl run41
  have run39 := prepend ha H39 (loaded ha H39) (op := i163) rfl (by decide) E40
    rfl rfl rfl obs40 run40
  exact run39

private theorem loadTopicTo17 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : v ≠ 5)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p17 i j x p) vout tail) :
    (W e m a) (.p15 i j x p) vout (loadTopic p .amd ++ tail) := by
  intro s42 H42 R42_rdi R42_rsi R42_rdx R42_rcx R42_r8 R42_r9 R42_rax R42_r11
  obtain ⟨s43,E43⟩ : ∃ b, b = step i172 s42 := ⟨_,rfl⟩
  obtain ⟨H43,D43,K43⟩ := i172Write H42 E43
  have loc43 : s42.regs.get .rdx + s42.regs.get .r11 = addr (a.records+p) := by
    rw [R42_rdx,R42_r11,← BitVec.ofNat_add] <;> rfl
  have obs43 : accessOf i172 s42 = [⟨false,addr (a.records+p),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i172,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc43
  have fit43 : Fits (a.records+p) 8 := by
    have hf := he.recordsFit
    unfold Fits at hf ⊢
    omega
  have R43_r10 : s43.regs.get .r10 = addr (v) := by
    rw [D43,loc43,H42.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit43,h2] <;> rfl
  obtain ⟨s44,E44⟩ : ∃ b, b = step i176 s43 := ⟨_,rfl⟩
  obtain ⟨H44,D44,K44⟩ := i176Write H43 E44
  have C44 : s44.flags = Flags.sub .q (addr (v)) (addr (5)) s43.flags := by
    rw [D44,R43_r10] <;> rfl
  obtain ⟨s45,E45⟩ : ∃ b, b = step i180 s44 := ⟨_,rfl⟩
  have small := SeenSize.u64At_lt m (a.records+p)
  rw [h2] at small
  have B44 : Cc.eval .ne s44.flags = true := by
    rw [C44,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (5) < 2^64)] <;> omega
  obtain ⟨H45,K45,Q45⟩ := jump180 ha H44 E45 true B44
  have run45 := rest s45 H45
    (by rw [K45,K44,K43 .rdi (by decide),R42_rdi])
    (by rw [K45,K44,K43 .rsi (by decide),R42_rsi])
    (by rw [K45,K44,K43 .rdx (by decide),R42_rdx])
    (by rw [K45,K44,K43 .rcx (by decide),R42_rcx])
    (by rw [K45,K44,K43 .r8 (by decide),R42_r8])
    (by rw [K45,K44,K43 .r9 (by decide),R42_r9])
    (by rw [K45,K44,K43 .rax (by decide),R42_rax])
    (by rw [K45,K44,K43 .r11 (by decide),R42_r11])
  have run44 := prepend ha H44 (loaded ha H44) (op := i180) rfl (by decide) E45
    rfl rfl rfl (items := []) rfl run45
  have run43 := prepend ha H43 (loaded ha H43) (op := i176) rfl (by decide) E44
    rfl rfl rfl (items := []) rfl run44
  have run42 := prepend ha H42 (loaded ha H42) (op := i172) rfl (by decide) E43
    rfl rfl rfl obs43 run43
  exact run42

private theorem loadTopicTo16 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : ¬(v ≠ 5))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p16 i j x p) vout tail) :
    (W e m a) (.p15 i j x p) vout (loadTopic p .amd ++ tail) := by
  intro s42 H42 R42_rdi R42_rsi R42_rdx R42_rcx R42_r8 R42_r9 R42_rax R42_r11
  obtain ⟨s43,E43⟩ : ∃ b, b = step i172 s42 := ⟨_,rfl⟩
  obtain ⟨H43,D43,K43⟩ := i172Write H42 E43
  have loc43 : s42.regs.get .rdx + s42.regs.get .r11 = addr (a.records+p) := by
    rw [R42_rdx,R42_r11,← BitVec.ofNat_add] <;> rfl
  have obs43 : accessOf i172 s42 = [⟨false,addr (a.records+p),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i172,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc43
  have fit43 : Fits (a.records+p) 8 := by
    have hf := he.recordsFit
    unfold Fits at hf ⊢
    omega
  have R43_r10 : s43.regs.get .r10 = addr (v) := by
    rw [D43,loc43,H42.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit43,h2] <;> rfl
  obtain ⟨s44,E44⟩ : ∃ b, b = step i176 s43 := ⟨_,rfl⟩
  obtain ⟨H44,D44,K44⟩ := i176Write H43 E44
  have C44 : s44.flags = Flags.sub .q (addr (v)) (addr (5)) s43.flags := by
    rw [D44,R43_r10] <;> rfl
  obtain ⟨s45,E45⟩ : ∃ b, b = step i180 s44 := ⟨_,rfl⟩
  have small := SeenSize.u64At_lt m (a.records+p)
  rw [h2] at small
  have B44 : Cc.eval .ne s44.flags = false := by
    rw [C44,unequal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (5) < 2^64)] <;> omega
  obtain ⟨H45,K45,Q45⟩ := jump180 ha H44 E45 false B44
  have run45 := rest s45 H45
    (by rw [K45,K44,K43 .rdi (by decide),R42_rdi])
    (by rw [K45,K44,K43 .rsi (by decide),R42_rsi])
    (by rw [K45,K44,K43 .rdx (by decide),R42_rdx])
    (by rw [K45,K44,K43 .rcx (by decide),R42_rcx])
    (by rw [K45,K44,K43 .r8 (by decide),R42_r8])
    (by rw [K45,K44,K43 .r9 (by decide),R42_r9])
    (by rw [K45,K44,K43 .rax (by decide),R42_rax])
    (by rw [K45,K44,K43 .r11 (by decide),R42_r11])
  have run44 := prepend ha H44 (loaded ha H44) (op := i180) rfl (by decide) E45
    rfl rfl rfl (items := []) rfl run45
  have run43 := prepend ha H43 (loaded ha H43) (op := i176) rfl (by decide) E44
    rfl rfl rfl (items := []) rfl run44
  have run42 := prepend ha H42 (loaded ha H42) (op := i172) rfl (by decide) E43
    rfl rfl rfl obs43 run43
  exact run42

private theorem readProposerTo18 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : v = x)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p18 i j) vout tail) :
    (W e m a) (.p16 i j x p) vout (readProposer p .amd ++ tail) := by
  intro s45 H45 R45_rdi R45_rsi R45_rdx R45_rcx R45_r8 R45_r9 R45_rax R45_r11
  obtain ⟨s46,E46⟩ : ∃ b, b = step i182 s45 := ⟨_,rfl⟩
  obtain ⟨H46,D46,K46⟩ := i182Write H45 E46
  have loc46 : s45.regs.get .rdx + s45.regs.get .r11 + addr 24 = addr (a.records+p+24) := by
    rw [R45_rdx,R45_r11,← BitVec.ofNat_add,← BitVec.ofNat_add] <;> rfl
  have obs46 : accessOf i182 s45 = [⟨false,addr (a.records+p+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i182,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc46
  have fit46 : Fits (a.records+p+24) 8 := by
    have hf := he.recordsFit
    unfold Fits at hf ⊢
    omega
  have R46_r10 : s46.regs.get .r10 = addr (v) := by
    rw [D46,loc46,H45.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit46,h2] <;> rfl
  obtain ⟨s47,E47⟩ : ∃ b, b = step i187 s46 := ⟨_,rfl⟩
  obtain ⟨H47,D47,K47⟩ := i187Write H46 E47
  have C47 : s47.flags = Flags.sub .q (addr (v)) (addr (x)) s46.flags := by
    rw [D47,R46_r10,K46 .rax (by decide),R45_rax] <;> rfl
  obtain ⟨s48,E48⟩ : ∃ b, b = step i190 s47 := ⟨_,rfl⟩
  have small := SeenSize.u64At_lt m (a.records+p+24)
  rw [h2] at small
  have B47 : Cc.eval .e s47.flags = true := by
    rw [C47,cc_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (x) < 2^64)] <;> omega
  obtain ⟨H48,K48,Q48⟩ := jump190 ha H47 E48 true B47
  have run48 := rest s48 H48
    (by rw [K48,K47,K46 .rdi (by decide),R45_rdi])
    (by rw [K48,K47,K46 .rsi (by decide),R45_rsi])
    (by rw [K48,K47,K46 .rdx (by decide),R45_rdx])
    (by rw [K48,K47,K46 .rcx (by decide),R45_rcx])
    (by rw [K48,K47,K46 .r8 (by decide),R45_r8])
    (by rw [K48,K47,K46 .r9 (by decide),R45_r9])
  have run47 := prepend ha H47 (loaded ha H47) (op := i190) rfl (by decide) E48
    rfl rfl rfl (items := []) rfl run48
  have run46 := prepend ha H46 (loaded ha H46) (op := i187) rfl (by decide) E47
    rfl rfl rfl (items := []) rfl run47
  have run45 := prepend ha H45 (loaded ha H45) (op := i182) rfl (by decide) E46
    rfl rfl rfl obs46 run46
  exact run45

private theorem readProposerTo17 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : ¬(v = x))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p17 i j x p) vout tail) :
    (W e m a) (.p16 i j x p) vout (readProposer p .amd ++ tail) := by
  intro s45 H45 R45_rdi R45_rsi R45_rdx R45_rcx R45_r8 R45_r9 R45_rax R45_r11
  obtain ⟨s46,E46⟩ : ∃ b, b = step i182 s45 := ⟨_,rfl⟩
  obtain ⟨H46,D46,K46⟩ := i182Write H45 E46
  have loc46 : s45.regs.get .rdx + s45.regs.get .r11 + addr 24 = addr (a.records+p+24) := by
    rw [R45_rdx,R45_r11,← BitVec.ofNat_add,← BitVec.ofNat_add] <;> rfl
  have obs46 : accessOf i182 s45 = [⟨false,addr (a.records+p+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i182,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc46
  have fit46 : Fits (a.records+p+24) 8 := by
    have hf := he.recordsFit
    unfold Fits at hf ⊢
    omega
  have R46_r10 : s46.regs.get .r10 = addr (v) := by
    rw [D46,loc46,H45.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit46,h2] <;> rfl
  obtain ⟨s47,E47⟩ : ∃ b, b = step i187 s46 := ⟨_,rfl⟩
  obtain ⟨H47,D47,K47⟩ := i187Write H46 E47
  have C47 : s47.flags = Flags.sub .q (addr (v)) (addr (x)) s46.flags := by
    rw [D47,R46_r10,K46 .rax (by decide),R45_rax] <;> rfl
  obtain ⟨s48,E48⟩ : ∃ b, b = step i190 s47 := ⟨_,rfl⟩
  have small := SeenSize.u64At_lt m (a.records+p+24)
  rw [h2] at small
  have B47 : Cc.eval .e s47.flags = false := by
    rw [C47,cc_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',ne_eq,decide_eq_true_eq,decide_eq_false_iff_not,
      Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (x) < 2^64)] <;> omega
  obtain ⟨H48,K48,Q48⟩ := jump190 ha H47 E48 false B47
  have run48 := rest s48 H48
    (by rw [K48,K47,K46 .rdi (by decide),R45_rdi])
    (by rw [K48,K47,K46 .rsi (by decide),R45_rsi])
    (by rw [K48,K47,K46 .rdx (by decide),R45_rdx])
    (by rw [K48,K47,K46 .rcx (by decide),R45_rcx])
    (by rw [K48,K47,K46 .r8 (by decide),R45_r8])
    (by rw [K48,K47,K46 .r9 (by decide),R45_r9])
    (by rw [K48,K47,K46 .rax (by decide),R45_rax])
    (by rw [K48,K47,K46 .r11 (by decide),R45_r11])
  have run47 := prepend ha H47 (loaded ha H47) (op := i190) rfl (by decide) E48
    rfl rfl rfl (items := []) rfl run48
  have run46 := prepend ha H46 (loaded ha H46) (op := i187) rfl (by decide) E47
    rfl rfl rfl (items := []) rfl run47
  have run45 := prepend ha H45 (loaded ha H45) (op := i182) rfl (by decide) E46
    rfl rfl rfl obs46 run46
  exact run45

private theorem skipRecordTo14 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+16 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p+8) = v) (_h3 : v < 2^32)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p14 i j x (p + (16 + roundUp8 v))) vout tail) :
    (W e m a) (.p17 i j x p) vout (skipRecord p .amd ++ tail) := by
  intro s48 H48 R48_rdi R48_rsi R48_rdx R48_rcx R48_r8 R48_r9 R48_rax R48_r11
  obtain ⟨s49,E49⟩ : ∃ b, b = step i192 s48 := ⟨_,rfl⟩
  obtain ⟨H49,D49,K49⟩ := i192Write H48 E49
  have loc49 : s48.regs.get .rdx + s48.regs.get .r11 + addr 8 = addr (a.records+p+8) := by
    rw [R48_rdx,R48_r11,← BitVec.ofNat_add,← BitVec.ofNat_add] <;> rfl
  have obs49 : accessOf i192 s48 = [⟨false,addr (a.records+p+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i192,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr,BitVec.add_assoc] using loc49
  have fit49 : Fits (a.records+p+8) 8 := by
    have hf := he.recordsFit
    unfold Fits at hf ⊢
    omega
  have R49_r10 : s49.regs.get .r10 = addr (v) := by
    rw [D49,loc49,H48.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit49,h2] <;> rfl
  obtain ⟨s50,E50⟩ : ∃ b, b = step i197 s49 := ⟨_,rfl⟩
  obtain ⟨H50,D50,K50⟩ := i197Write H49 E50
  have R50_r10 : s50.regs.get .r10 = addr (v+(23)) := by
    rw [D50,R49_r10,show (23 : Val) = addr 23 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s51,E51⟩ : ∃ b, b = step i201 s50 := ⟨_,rfl⟩
  obtain ⟨H51,D51,K51⟩ := i201Write H50 E51
  have R51_r10 : s51.regs.get .r10 = addr (16 + roundUp8 v) := by
    rw [D51,R50_r10,show (-8 : Val) = -8#64 from rfl,padded] <;> rfl
  obtain ⟨s52,E52⟩ : ∃ b, b = step i205 s51 := ⟨_,rfl⟩
  obtain ⟨H52,D52,K52⟩ := i205Write H51 E52
  have R52_r11 : s52.regs.get .r11 = addr (p+(16 + roundUp8 v)) := by
    rw [D52,K51 .r11 (by decide),K50 .r11 (by decide),K49 .r11 (by decide),R48_r11,R51_r10,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s53,E53⟩ : ∃ b, b = step i208 s52 := ⟨_,rfl⟩
  obtain ⟨H53,K53⟩ := jump208 ha H52 E53
  have run53 := rest s53 H53
    (by rw [K53,K52 .rdi (by decide),K51 .rdi (by decide),K50 .rdi (by decide),K49 .rdi (by decide),R48_rdi])
    (by rw [K53,K52 .rsi (by decide),K51 .rsi (by decide),K50 .rsi (by decide),K49 .rsi (by decide),R48_rsi])
    (by rw [K53,K52 .rdx (by decide),K51 .rdx (by decide),K50 .rdx (by decide),K49 .rdx (by decide),R48_rdx])
    (by rw [K53,K52 .rcx (by decide),K51 .rcx (by decide),K50 .rcx (by decide),K49 .rcx (by decide),R48_rcx])
    (by rw [K53,K52 .r8 (by decide),K51 .r8 (by decide),K50 .r8 (by decide),K49 .r8 (by decide),R48_r8])
    (by rw [K53,K52 .r9 (by decide),K51 .r9 (by decide),K50 .r9 (by decide),K49 .r9 (by decide),R48_r9])
    (by rw [K53,K52 .rax (by decide),K51 .rax (by decide),K50 .rax (by decide),K49 .rax (by decide),R48_rax])
    (by rw [K53,R52_r11])
  have run52 := prepend ha H52 (loaded ha H52) (op := i208) rfl (by decide) E53
    rfl rfl rfl (items := []) rfl run53
  have run51 := prepend ha H51 (loaded ha H51) (op := i205) rfl (by decide) E52
    rfl rfl rfl (items := []) rfl run52
  have run50 := prepend ha H50 (loaded ha H50) (op := i201) rfl (by decide) E51
    rfl rfl rfl (items := []) rfl run51
  have run49 := prepend ha H49 (loaded ha H49) (op := i197) rfl (by decide) E50
    rfl rfl rfl (items := []) rfl run50
  have run48 := prepend ha H48 (loaded ha H48) (op := i192) rfl (by decide) E49
    rfl rfl rfl obs49 run49
  exact run48

private theorem bothTickTo19 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p19 i (j+8)) vout tail) :
    (W e m a) (.p18 i j) vout (bothTick .amd ++ tail) := by
  intro s53 H53 R53_rdi R53_rsi R53_rdx R53_rcx R53_r8 R53_r9
  obtain ⟨s54,E54⟩ : ∃ b, b = step i210 s53 := ⟨_,rfl⟩
  obtain ⟨H54,D54,K54⟩ := i210Write H53 E54
  have R54_r9 : s54.regs.get .r9 = addr (j+(8)) := by
    rw [D54,R53_r9,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_add] <;> rfl
  have run54 := rest s54 H54
    (by rw [K54 .rdi (by decide),R53_rdi])
    (by rw [K54 .rsi (by decide),R53_rsi])
    (by rw [K54 .rdx (by decide),R53_rdx])
    (by rw [K54 .rcx (by decide),R53_rcx])
    (by rw [K54 .r8 (by decide),R53_r8])
    R54_r9
  have run53 := prepend ha H53 (loaded ha H53) (op := i210) rfl (by decide) E54
    rfl rfl rfl (items := []) rfl run54
  exact run53

private theorem leftTickTo9 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 (i+8) j) vout tail) :
    (W e m a) (.p19 i j) vout (leftTick .amd ++ tail) := by
  intro s54 H54 R54_rdi R54_rsi R54_rdx R54_rcx R54_r8 R54_r9
  obtain ⟨s55,E55⟩ : ∃ b, b = step i214 s54 := ⟨_,rfl⟩
  obtain ⟨H55,D55,K55⟩ := i214Write H54 E55
  have R55_r8 : s55.regs.get .r8 = addr (i+(8)) := by
    rw [D55,R54_r8,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s56,E56⟩ : ∃ b, b = step i218 s55 := ⟨_,rfl⟩
  obtain ⟨H56,K56⟩ := jump218 ha H55 E56
  have run56 := rest s56 H56
    (by rw [K56,K55 .rdi (by decide),R54_rdi])
    (by rw [K56,K55 .rsi (by decide),R54_rsi])
    (by rw [K56,K55 .rdx (by decide),R54_rdx])
    (by rw [K56,K55 .rcx (by decide),R54_rcx])
    (by rw [K56,R55_r8])
    (by rw [K56,K55 .r9 (by decide),R54_r9])
  have run55 := prepend ha H55 (loaded ha H55) (op := i218) rfl (by decide) E56
    rfl rfl rfl (items := []) rfl run56
  have run54 := prepend ha H54 (loaded ha H54) (op := i214) rfl (by decide) E55
    rfl rfl rfl (items := []) rfl run55
  exact run54

private theorem rightTickTo9 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 i (j+8)) vout tail) :
    (W e m a) (.p20 i j) vout (rightTick .amd ++ tail) := by
  intro s56 H56 R56_rdi R56_rsi R56_rdx R56_rcx R56_r8 R56_r9
  obtain ⟨s57,E57⟩ : ∃ b, b = step i220 s56 := ⟨_,rfl⟩
  obtain ⟨H57,D57,K57⟩ := i220Write H56 E57
  have R57_r9 : s57.regs.get .r9 = addr (j+(8)) := by
    rw [D57,R56_r9,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s58,E58⟩ : ∃ b, b = step i224 s57 := ⟨_,rfl⟩
  obtain ⟨H58,K58⟩ := jump224 ha H57 E58
  have run58 := rest s58 H58
    (by rw [K58,K57 .rdi (by decide),R56_rdi])
    (by rw [K58,K57 .rsi (by decide),R56_rsi])
    (by rw [K58,K57 .rdx (by decide),R56_rdx])
    (by rw [K58,K57 .rcx (by decide),R56_rcx])
    (by rw [K58,K57 .r8 (by decide),R56_r8])
    (by rw [K58,R57_r9])
  have run57 := prepend ha H57 (loaded ha H57) (op := i224) rfl (by decide) E58
    rfl rfl rfl (items := []) rfl run58
  have run56 := prepend ha H56 (loaded ha H56) (op := i220) rfl (by decide) E57
    rfl rfl rfl (items := []) rfl run57
  exact run56

private theorem miss (ha : admitted e m a) (he : Entry m a) : (W e m a) .p21 0 (doneRows .amd) := by
  intro s58 H58 R58_rcx
  obtain ⟨s59,E59⟩ : ∃ b, b = step i226 s58 := ⟨_,rfl⟩
  obtain ⟨H59,D59,K59⟩ := i226Write H58 E59
  have R59_rax : s59.regs.get .rax = addr (0) := by
    rw [D59] <;> rfl
  obtain ⟨s60,E60⟩ : ∃ b, b = step i228 s59 := ⟨_,rfl⟩
  obtain ⟨H60,K60⟩ := jump228 ha H59 E60
  have run60 := finish he ha s60 H60 (by rw [K60,K59 .rcx (by decide),R58_rcx]) 0 (by rw [K60,R59_rax])
  have run59 := prepend ha H59 (loaded ha H59) (op := i228) rfl (by decide) E60
    rfl rfl rfl (items := []) rfl run60
  have run58 := prepend ha H58 (loaded ha H58) (op := i226) rfl (by decide) E59
    rfl rfl rfl (items := []) rfl run59
  exact run58

private theorem hit (ha : admitted e m a) (he : Entry m a) : (W e m a) .p22 1 (accept .amd ++ publishFlag .amd) := by
  intro s60 H60 R60_rcx
  obtain ⟨s61,E61⟩ : ∃ b, b = step i230 s60 := ⟨_,rfl⟩
  obtain ⟨H61,D61,K61⟩ := i230Write H60 E61
  have R61_rax : s61.regs.get .rax = addr (1) := by
    rw [D61] <;> rfl
  have run61 := finish he ha s61 H61 (by rw [K61 .rcx (by decide),R60_rcx]) 1 R61_rax
  have run60 := prepend ha H60 (loaded ha H60) (op := i230) rfl (by decide) E61
    rfl rfl rfl (items := []) rfl run61
  exact run60

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref a) (trace e a) (accesses e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have st : Steps a m .amd (W e m a) :=
    ⟨checkSizeTo21 ha he,
     checkSizeTo1 ha he,
     checkAlignmentTo21 ha he,
     checkAlignmentTo2 ha he,
     checkFirstTo21 ha he,
     checkFirstTo3 ha he,
     checkMiddleTo21 ha he,
     checkMiddleTo4 ha he,
     checkResidueTo21 ha he,
     checkResidueTo5 ha he,
     checkEndTo21 ha he,
     checkEndTo6 ha he,
     checkInnerTo21 ha he,
     checkInnerTo7 ha he,
     checkSecondTo21 ha he,
     checkSecondTo8 ha he,
     setStartTo9 ha he,
     leftEndTo21 ha he,
     leftEndTo10 ha he,
     rightEndTo21 ha he,
     rightEndTo11 ha he,
     loadPairTo19 ha he,
     loadPairTo12 ha he,
     compareGreaterTo20 ha he,
     compareGreaterTo13 ha he,
     resetRecordsTo14 ha he,
     recordEndTo22 ha he,
     recordEndTo15 ha he,
     loadTopicTo17 ha he,
     loadTopicTo16 ha he,
     readProposerTo18 ha he,
     readProposerTo17 ha he,
     skipRecordTo14 ha he,
     bothTickTo19 ha he,
     leftTickTo9 ha he,
     rightTickTo9 ha he,
     miss ha he,hit ha he⟩
  exact startRun st he e.cpu H0 (ha.2.argValues 0 (by simp [argsList]))
    (ha.2.argValues 1 (by simp [argsList])) (ha.2.argValues 2 (by simp [argsList]))
    (ha.2.argValues 3 (by simp [argsList]))

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)




private def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    x = ⟨true, addr a.out, 8⟩ ∨
    (∃ d n, d+n ≤ a.size ∧ x = ⟨false,addr (a.bytes+d),n⟩) ∨
    (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.lengths+d),8⟩) ∨
    (∃ d, d+8 ≤ used a.draft ∧ x = ⟨false,addr (a.records+d),8⟩)

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (hx : x ∈ accesses e a) : okAccess e a x := by
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨⟨i,t⟩,hr,hx⟩ := List.mem_flatMap.mp hx
    have h := (pathOk a .amd m he).2 _ hr
    apply Or.inr
    cases t <;> simp only [dataRow,List.mem_singleton,List.not_mem_nil] at hx
    · exact .inr (.inl ⟨_,_,h,hx⟩)
    · exact .inr (.inr (.inl ⟨_,h,hx⟩))
    · exact .inr (.inr (.inr ⟨_,h,hx⟩))
    · exact .inl hx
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


  rcases allowed e m a he x hraw with rfl | rfl | ⟨d,n,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < n := List.mem_range.mp hj
    exact Or.inl (by
      simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.bytesFit (by omega : d+j < a.size))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr <| Or.inl (by
      simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.lengthsFit (by omega : d+j < 16))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr <| Or.inr (by
      simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.recordsFit (by omega : d+j < used a.draft))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem lengthBound (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e a).length ≤ stepBound m a := by
  rw [trace,List.length_map]
  exact (pathOk a .amd m he).1

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e a).length ≤ stepBound m a := lengthBound e m a he
  have live : (trace e a).map Prod.snd ≠ [] := by
    simp [trace,path,checkSize]
  generalize trace e a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref a) := by
    have h : ref a < 2^64 := bound a
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref a)) he.outFits).trans
      (show (addr (ref a)).toNat = ref a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref a) he q hq,ha.2.memory]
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

abbrev ControlTrace : Prop := Lantern.Reference.ProduceTakesSlashing.ControlTrace machine controlExecution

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
  let args : Args := ⟨0x20038, 0x20080, 0x21000, 0x30000, 0, 0, 0, 0, 0, [], [], []⟩
  let mem : Mem := mkCodeMem base (imageBytes)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.bytes)).set .rsi (addr args.lengths)).set .rdx (addr args.records)).set .rcx
      (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    change Entry mem.read args
    constructor
    all_goals first | (unfold Fits; decide +kernel) | (unfold Apart; decide +kernel) | decide +kernel |
      exact True.intro | (intro h; exact False.elim ((show ¬464 ≤ args.size by decide +kernel) h)) |
      (intro h; exact False.elim ((show ¬outer args by decide +kernel) h)) |
      (intro h; exact False.elim ((show ¬framed args by decide +kernel) h))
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0 p ∨ Within 0x20080 16 p ∨ Within 0x21000 0 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.ProduceTakesSlashing
