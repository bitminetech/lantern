import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.ProduceInSlashing
import LanternModels.X86_64.lantern_produce_in_slashingImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProduceInSlashing

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceInSlashing Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_produce_in_slashing.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 7*(a.first+a.second)+36



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i7 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm (16)), 4⟩
private def i11 : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm (8)), 4⟩
private def i15 : Instr := ⟨.jcc .b (70), 2⟩
private def i17 : Instr := ⟨.mov .d (.reg .rcx) (.mem { base := some .rsi, disp := 0 }), 2⟩
private def i19 : Instr := ⟨.mov .d (.reg .r10) (.mem { base := some .rsi, disp := 4 }), 4⟩
private def i23 : Instr := ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩
private def i26 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
private def i29 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
private def i32 : Instr := ⟨.jcc .ae (53), 2⟩
private def i34 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rsi, index := some .rcx }), 3⟩
private def i37 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def i40 : Instr := ⟨.lea .q .rcx { base := some .rax, disp := 8 }, 4⟩
private def i44 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
private def i47 : Instr := ⟨.jcc .a (38), 2⟩
private def i49 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi, index := some .rax }) (.reg .rdi), 4⟩
private def i53 : Instr := ⟨.jcc .e (6), 2⟩
private def i55 : Instr := ⟨.bin .add .q (.reg .rax) (.imm (8)), 4⟩
private def i59 : Instr := ⟨.jmp (.rel (-21)), 2⟩
private def i61 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩
private def i64 : Instr := ⟨.jcc .ne (14), 2⟩
private def i66 : Instr := ⟨.mov .d (.reg .r11) (.imm 1), 6⟩
private def i72 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩
private def i75 : Instr := ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
private def i78 : Instr := ⟨.jmp (.rel (-51)), 2⟩
private def i80 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i85 : Instr := ⟨.jmp (.rel (2)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x3f]),
   (3, i3, [0x4c, 0x8b, 0x46, 0x08]),
   (7, i7, [0x48, 0x83, 0xc6, 0x10]),
   (11, i11, [0x49, 0x83, 0xf8, 0x08]),
   (15, i15, [0x72, 0x46]),
   (17, i17, [0x8b, 0x0e]),
   (19, i19, [0x44, 0x8b, 0x56, 0x04]),
   (23, i23, [0x4d, 0x89, 0xd1]),
   (26, i26, [0x45, 0x31, 0xdb]),
   (29, i29, [0x4c, 0x39, 0xc9]),
   (32, i32, [0x73, 0x35]),
   (34, i34, [0x8b, 0x04, 0x0e]),
   (37, i37, [0x48, 0x01, 0xc8]),
   (40, i40, [0x48, 0x8d, 0x48, 0x08]),
   (44, i44, [0x4c, 0x39, 0xc9]),
   (47, i47, [0x77, 0x26]),
   (49, i49, [0x48, 0x39, 0x3c, 0x06]),
   (53, i53, [0x74, 0x06]),
   (55, i55, [0x48, 0x83, 0xc0, 0x08]),
   (59, i59, [0xeb, 0xeb]),
   (61, i61, [0x4d, 0x85, 0xdb]),
   (64, i64, [0x75, 0x0e]),
   (66, i66, [0x41, 0xbb, 0x01, 0x00, 0x00, 0x00]),
   (72, i72, [0x4c, 0x89, 0xd1]),
   (75, i75, [0x4d, 0x89, 0xc1]),
   (78, i78, [0xeb, 0xcd]),
   (80, i80, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (85, i85, [0xeb, 0x02]),
   (87, zeroStatus, [0x31, 0xc0]),
   (89, publish, [0x48, 0x89, 0x02]),
   (92, zeroStatus, [0x31, 0xc0]),
   (94, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 95 := by decide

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
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.ms = none ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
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
    (fits : i + op.len ≤ 95) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,liveF,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,liveF,frame,?_,?_,?_⟩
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 95)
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
  obtain ⟨liveF,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,liveF,mf.trans p.memory,?_,rfl,?_⟩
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
    (outArg : s.regs.get .rdx = addr a.out) (val : s.regs.get .rax = addr v) :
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
  [(e.base+89,publish),(e.base+92,zeroStatus),(e.base+94,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 89 e.cpu.mem)
    (out : b.regs.get .rdx = addr a.out) (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 89 v b c B hc out val
  obtain ⟨D,z,_⟩ := zeroStatusWrite C hd
  have last := done he ha v 94 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rdi ((s.mem.readSize .q (s.regs.get .rdi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setReg .q .r8 ((s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rsi) (16#64) s.flags)).setReg .q .rsi (s.regs.get .rsi + 16#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s =
      (s.setReg .d .rcx (s.mem.readSize .d (s.regs.get .rsi + addr 0))).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i19Step {s : Cpu} (h : s.ms = none) :
    X86.step i19 s =
      (s.setReg .d .r10 (s.mem.readSize .d (s.regs.get .rsi + addr 4))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      (s.setReg .q .r9 (s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r11 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i34Step {s : Cpu} (h : s.ms = none) :
    X86.step i34 s =
      (s.setReg .d .rax (s.mem.readSize .d (s.regs.get .rsi + s.regs.get .rcx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i37Step {s : Cpu} (h : s.ms = none) :
    X86.step i37 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i40Step {s : Cpu} (h : s.ms = none) :
    X86.step i40 s =
      (s.setReg .q .rcx (s.regs.get .rax + addr 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (8#64) s.flags)).setReg .q .rax (s.regs.get .rax + 8#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step i66 s =
      (s.setReg .d .r11 (1#64)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i72Step {s : Cpu} (h : s.ms = none) :
    X86.step i72 s =
      (s.setReg .q .rcx (s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i75Step {s : Cpu} (h : s.ms = none) :
    X86.step i75 s =
      (s.setReg .q .r9 (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (8#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]
  <;> rfl

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .r9) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]
  <;> rfl

private theorem i44Step {s : Cpu} (h : s.ms = none) :
    X86.step i44 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .r9) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]
  <;> rfl

private theorem i49Step {s : Cpu} (h : s.ms = none) :
    X86.step i49 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rax)) (s.regs.get .rdi) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]
  <;> rfl

private theorem i61Step {s : Cpu} (h : s.ms = none) :
    X86.step i61 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r11) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = ((s.mem.readSize .q (s.regs.get .rdi + addr 0))) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = ((s.mem.readSize .q (s.regs.get .rsi + addr 8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + 16#64) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+2) mem ∧ b.regs.get .rcx = (Value.writeView .d (s.regs.get .rcx) (s.mem.readSize .d (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i19Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i19 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (Value.writeView .d (s.regs.get .r10) (s.mem.readSize .d (s.regs.get .rsi + addr 4))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i19Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r10) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (0) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i34Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (Value.writeView .d (s.regs.get .rax) (s.mem.readSize .d (s.regs.get .rsi + s.regs.get .rcx))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i34Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i37Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .rcx) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i37Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i40Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rax + addr 8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i40Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i55Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 8#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i55Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i66 s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (1#64) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i72Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .r10) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i72Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i75Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i75 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r8) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i75Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hrcx hrsi hrdi hr8 hr9 hr10 hr11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i11Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+4) mem ∧ Cc.eval .b b.flags = decide ((s.regs.get .r8).toNat < (8#64).toNat) ∧ b.regs = s.regs := by
  rw [hb,i11Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow ..

private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+3) mem ∧ Cc.eval .ae b.flags = decide ((s.regs.get .rcx).toNat ≥ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i44Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+3) mem ∧ Cc.eval .a b.flags = decide ((s.regs.get .rcx).toNat > (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i44Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i49Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+4) mem ∧ Cc.eval .e b.flags = decide ((s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rax)) = s.regs.get .rdi) ∧ b.regs = s.regs := by
  rw [hb,i49Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact cc_eq ..

private theorem i61Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+3) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r11 ≠ 0#64) ∧ b.regs = s.regs := by
  rw [hb,i61Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem jump15 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 15 e.cpu.mem) (ht : t = step i15 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 87 else 17) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 17 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (70) = e.base + addr 87 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (70)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨87,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 87 else e.base+addr 17} := by
    rw [ht,i15,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump32 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 32 e.cpu.mem) (ht : t = step i32 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 87 else 34) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 34 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (53) = e.base + addr 87 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (53)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨87,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 87 else e.base+addr 34} := by
    rw [ht,i32,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump47 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 47 e.cpu.mem) (ht : t = step i47 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .a s.flags = decide P) :
    At e t (if P then 87 else 49) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 49 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (38) = e.base + addr 87 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (38)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨87,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 87 else e.base+addr 49} := by
    rw [ht,i47,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump53 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 53 e.cpu.mem) (ht : t = step i53 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 61 else 55) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 55 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 61 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨61,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 61 else e.base+addr 55} := by
    rw [ht,i53,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump64 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 64 e.cpu.mem) (ht : t = step i64 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 80 else 66) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 66 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (14) = e.base + addr 80 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (14)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨80,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 80 else e.base+addr 66} := by
    rw [ht,i64,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


def missPath (e : Env) (_a : Args) : Log :=
  (e.base+addr 87,zeroStatus) :: endLog e

def hitPath (e : Env) (_a : Args) : Log :=
  (e.base+addr 61,i61) :: (e.base+addr 64,i64) :: (e.base+addr 80,i80) :: (e.base+addr 85,i85) :: endLog e

def path (e : Env) (m : Memory) (a : Args)
    (tail : Log) : Nat → Nat → Log
  | _, 0 => (e.base+addr 40,i40) :: (e.base+addr 44,i44) :: (e.base+addr 47,i47) ::
    missPath e a
  | d, n+1 => (e.base+addr 40,i40) :: (e.base+addr 44,i44) :: (e.base+addr 47,i47) ::
    (e.base+addr 49,i49) :: (e.base+addr 53,i53) :: (if value m a d = needle m a then tail else
      (e.base+addr 55,i55) :: (e.base+addr 59,i59) :: path e m a tail (d+8) n)

def beginPath (e : Env) (m : Memory) (a : Args)
    (tail : Log) (start n : Nat) : Log :=
  (e.base+addr 29,i29) :: (e.base+addr 32,i32) :: (e.base+addr 34,i34) ::
    (e.base+addr 37,i37) :: path e m a tail (start+228) n

def secondPath (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 61,i61) :: (e.base+addr 64,i64) :: (e.base+addr 66,i66) :: (e.base+addr 72,i72) :: (e.base+addr 75,i75) ::
    (e.base+addr 78,i78) :: beginPath e m a (hitPath e a) (mid a) a.second

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 7,i7) ::
    (e.base+addr 11,i11) :: (e.base+addr 15,i15) :: (e.base+addr 17,i17) ::
    (e.base+addr 19,i19) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) ::
    beginPath e m a (secondPath e m a) 8 a.first


def missItems (e : Env) (a : Args) : List DataAccess :=
  exitData e a

def hitItems (e : Env) (a : Args) : List DataAccess :=
  exitData e a

def items (e : Env) (m : Memory) (a : Args)
    (tail : List DataAccess) : Nat → Nat → List DataAccess
  | _, 0 => missItems e a
  | d, n+1 => ⟨false,addr (base a+d),8⟩ :: (if value m a d = needle m a then tail else
      items e m a tail (d+8) n)

def beginItems (e : Env) (m : Memory) (a : Args)
    (tail : List DataAccess) (start n : Nat) : List DataAccess :=
  ⟨false,addr (base a+start),4⟩ :: items e m a tail (start+228) n

def secondItems (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  beginItems e m a (hitItems e a) (mid a) a.second

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.index),8⟩ :: ⟨false,addr (a.record+8),8⟩ :: ⟨false,addr (base a),4⟩ ::
    ⟨false,addr (base a+4),4⟩ :: beginItems e m a (secondItems e m a) 8 a.first


private theorem natWord (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem equalWord (m : Lantern.Reference.Memory) (a : Args) (d : Nat) :
    addr (value m a d) = addr (needle m a) ↔ value m a d = needle m a := by
  rw [← BitVec.toNat_inj,value,needle,natWord,natWord]

private def Found (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : Log) (acc : List DataAccess) : Prop :=
  ∀ s, At e s 61 e.cpu.mem →
    s.regs.get .rdi = addr (needle m a) →
    s.regs.get .rsi = addr (base a) →
    s.regs.get .r11 = addr (flag) →
    s.regs.get .r8 = addr (total a) →
    s.regs.get .r10 = addr (mid a) →
    Runs e a s (ref m a) (tail) (acc)

private def Loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : Log) (acc : List DataAccess) (d n : Nat) : Prop :=
  ∀ s, At e s 40 e.cpu.mem →
    s.regs.get .rdi = addr (needle m a) →
    s.regs.get .rsi = addr (base a) →
    s.regs.get .r11 = addr (flag) →
    s.regs.get .r8 = addr (total a) →
    s.regs.get .r10 = addr (mid a) →
    s.regs.get .rax = addr (d) →
    s.regs.get .r9 = addr (d+8*n) →
    Runs e a s (ref m a) (path e m a tail d n) (items e m a acc d n)

private def Begin (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : Log) (acc : List DataAccess) (start n : Nat) : Prop :=
  ∀ s, At e s 29 e.cpu.mem →
    s.regs.get .rdi = addr (needle m a) →
    s.regs.get .rsi = addr (base a) →
    s.regs.get .r11 = addr (flag) →
    s.regs.get .r8 = addr (total a) →
    s.regs.get .r10 = addr (mid a) →
    s.regs.get .rcx = addr (start) →
    s.regs.get .r9 = addr (start+228+8*n) →
    Runs e a s (ref m a) (beginPath e m a tail start n) (beginItems e m a acc start n)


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

private theorem jump59 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 59 e.cpu.mem) (ht : t = step i59 s) :
    At e t 40 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-21) = e.base + addr 40 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-21)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨40,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i59,step_jmp_rel (-21) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump78 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 78 e.cpu.mem) (ht : t = step i78 s) :
    At e t 29 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-51) = e.base + addr 29 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-51)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨29,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i78,step_jmp_rel (-51) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump85 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 85 e.cpu.mem) (ht : t = step i85 s) :
    At e t 89 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (2) = e.base + addr 89 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (2)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨89,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i85,step_jmp_rel (2) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem failSearch {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (eq : ref m a = 0) (s87 : Cpu) (H87 : At e s87 87 e.cpu.mem) :
    Runs e a s87 (ref m a) (missPath e a) (missItems e a) := by
  obtain ⟨s89,eq87⟩ : ∃ b, b = step zeroStatus s87 := ⟨_,rfl⟩
  obtain ⟨H89,val87,_⟩ := zeroStatusWrite H87 eq87
  have tail := finish he ha _ H89 (H89.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) |>.trans (ha.2.argValues 2 (by simp [argsList])))
    (ref m a) (by rw [val87,eq]; rfl)
  have run87 := prepend ha H87 (loaded ha H87) (op := zeroStatus) rfl (by change 87 + 2 ≤ 95; decide) eq87 rfl rfl rfl (items := []) rfl tail
  exact run87

private theorem succeed {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (eq : ref m a = 1) :
    Found e m a 1 (hitPath e a) (hitItems e a) := by
  intro s61 H61 nd buf tag len cut
  obtain ⟨s64,eq61⟩ : ∃ b, b = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H64,cc61,regs61⟩ := i61Write H61 eq61
  obtain ⟨s66,eq64⟩ : ∃ b, b = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H66,regs64⟩ := jump64 ha H64 eq64 (True) (by
    rw [cc61,tag];rfl)
  let s80 := s66
  have H80 : At e s80 80 e.cpu.mem := H66
  obtain ⟨s85,eq80⟩ : ∃ b, b = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H85,v,_⟩ := i80Write H80 eq80
  obtain ⟨s87,eq85⟩ : ∃ b, b = step i85 s85 := ⟨_,rfl⟩
  obtain ⟨H87,regs⟩ := jump85 ha H85 eq85
  have tail := finish he ha _ H87 (H87.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) |>.trans (ha.2.argValues 2 (by simp [argsList])))
    (ref m a) (by rw [regs,v,eq])
  have run85 := prepend ha H85 (loaded ha H85) (op := i85) rfl (by change 85 + 2 ≤ 95; decide) eq85 rfl rfl rfl (items := []) rfl tail
  have run80 := prepend ha H80 (loaded ha H80) (op := i80) rfl (by change 80 + 5 ≤ 95; decide) eq80 rfl rfl rfl (items := []) rfl run85
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by change 64 + 2 ≤ 95; decide) eq64 rfl rfl rfl (items := []) rfl run80
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by change 61 + 3 ≤ 95; decide) eq61 rfl rfl rfl (items := []) rfl run64
  exact run61

private theorem loop {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (flag : Nat) (tail : Log) (acc : List DataAccess) (d n : Nat)
    (fit : d+8*n ≤ total a) (aligned : d % 4 = 0)
    (yes : scan m a d n = true → Found e m a flag tail acc)
    (no : scan m a d n = false → ref m a = 0) :
    Loop e m a flag tail acc d n := by
  have cap := he.small
  induction n generalizing d with
  | zero =>
    intro s40 H40 nd buf tag len cut cur hi
    have miss := no rfl
    rw [path,items]
    obtain ⟨s44,eq40⟩ : ∃ b, b = step i40 s40 := ⟨_,rfl⟩
    obtain ⟨H44,v40,keep40⟩ := i40Write H40 eq40
    rw [cur,← BitVec.ofNat_add] at v40
    obtain ⟨s47,eq44⟩ : ∃ b, b = step i44 s44 := ⟨_,rfl⟩
    obtain ⟨H47,v44,regs44⟩ := i44Write H44 eq44
    obtain ⟨s49,eq47⟩ : ∃ b, b = step i47 s47 := ⟨_,rfl⟩
    obtain ⟨H49,regs47⟩ := jump47 ha H47 eq47 (True) (by
      rw [v44,v40,keep40 .r9 (by decide),hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : d+8 < 2^64),Nat.mod_eq_of_lt (by omega : d+8*0 < 2^64)]
      apply Bool.eq_iff_iff.mpr
      simp <;> omega)
    have tail := failSearch he ha miss _ H49
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 2 ≤ 95; decide) eq47 rfl rfl rfl (items := []) rfl tail
    have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by change 44 + 3 ≤ 95; decide) eq44 rfl rfl rfl (items := []) rfl run47
    have run40 := prepend ha H40 (loaded ha H40) (op := i40) rfl (by change 40 + 4 ≤ 95; decide) eq40 rfl rfl rfl (items := []) rfl run44
    exact run40

  | succ n ih =>
    have next : ∀ (h : value m a d ≠ needle m a),
        Loop e m a flag tail acc (d+8) n := by
      intro h
      apply ih (d+8) (by omega) (by omega)
      · intro eq;apply yes;rw [scan,ite_eq_right h,eq]
      · intro eq;apply no;rw [scan,ite_eq_right h,eq]
    have found (eq : value m a d = needle m a) := yes (by rw [scan,ite_eq_left eq])
    intro s40 H40 nd buf tag len cut cur hi
    rw [path,items]
    obtain ⟨s44,eq40⟩ : ∃ b, b = step i40 s40 := ⟨_,rfl⟩
    obtain ⟨H44,v40,keep40⟩ := i40Write H40 eq40
    rw [cur,← BitVec.ofNat_add] at v40
    obtain ⟨s47,eq44⟩ : ∃ b, b = step i44 s44 := ⟨_,rfl⟩
    obtain ⟨H47,v44,regs44⟩ := i44Write H44 eq44
    obtain ⟨s49,eq47⟩ : ∃ b, b = step i47 s47 := ⟨_,rfl⟩
    obtain ⟨H49,regs47⟩ := jump47 ha H47 eq47 (False) (by
      rw [v44,v40,keep40 .r9 (by decide),hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : d+8 < 2^64),Nat.mod_eq_of_lt (by omega : d+8*(n+1) < 2^64)]
      apply Bool.eq_iff_iff.mpr
      simp <;> omega)
    change At e s49 49 e.cpu.mem at H49
    obtain ⟨s53,eq49⟩ : ∃ b, b = step i49 s49 := ⟨_,rfl⟩
    obtain ⟨H53,v49,regs49⟩ := i49Write H49 eq49
    have loc : s49.regs.get .rsi + s49.regs.get .rax = addr (base a+d) := by
      rw [regs47,regs44,keep40 .rsi (by decide),buf,keep40 .rax (by decide),cur,← BitVec.ofNat_add]
    have load : s49.mem.readSize .q (s49.regs.get .rsi + s49.regs.get .rax) = addr (value m a d) := by
      rw [loc,H49.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (base a+d) 8 by
        have hf := he.recordFit;unfold Fits extent at hf;unfold Fits base;omega)
    have obs49 : accessOf i49 s49 = [⟨false,addr (base a+d),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i49,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
      simpa [addr] using loc
    obtain ⟨s55,eq53⟩ : ∃ b, b = step i53 s53 := ⟨_,rfl⟩
    obtain ⟨H55,regs53⟩ := jump53 ha H53 eq53 (value m a d = needle m a) (by
      rw [v49,load,regs47,regs44,keep40 .rdi (by decide),nd];simp only [equalWord])
    by_cases eq : value m a d = needle m a
    case pos =>
      simp only [ite_eq_left eq] at H55 ⊢
      have last := found eq _ H55
        (by rw [regs53,regs49,regs47,regs44,keep40 .rdi (by decide),nd] <;> rfl)
        (by rw [regs53,regs49,regs47,regs44,keep40 .rsi (by decide),buf] <;> rfl)
        (by rw [regs53,regs49,regs47,regs44,keep40 .r11 (by decide),tag] <;> rfl)
        (by rw [regs53,regs49,regs47,regs44,keep40 .r8 (by decide),len] <;> rfl)
        (by rw [regs53,regs49,regs47,regs44,keep40 .r10 (by decide),cut] <;> rfl)
      have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by change 53 + 2 ≤ 95; decide) eq53 rfl rfl rfl (items := []) rfl last
      have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 4 ≤ 95; decide) eq49 rfl rfl rfl obs49 run53
      have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 2 ≤ 95; decide) eq47 rfl rfl rfl (items := []) rfl run49
      have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by change 44 + 3 ≤ 95; decide) eq44 rfl rfl rfl (items := []) rfl run47
      have run40 := prepend ha H40 (loaded ha H40) (op := i40) rfl (by change 40 + 4 ≤ 95; decide) eq40 rfl rfl rfl (items := []) rfl run44
      exact run40

    simp only [ite_eq_right eq] at H55 ⊢
    obtain ⟨s59,eq55⟩ : ∃ b, b = step i55 s55 := ⟨_,rfl⟩
    obtain ⟨H59,v55,keep55⟩ := i55Write H55 eq55
    rw [regs53,regs49,regs47,regs44,keep40 .rax (by decide),cur,← BitVec.ofNat_add] at v55
    obtain ⟨s61,eq59⟩ : ∃ b, b = step i59 s59 := ⟨_,rfl⟩
    obtain ⟨H61,regs59⟩ := jump59 ha H59 eq59
    have endEq : d+8+8*n = d+8*(n+1) := by omega
    have last := next eq _ H61
        (by rw [regs59,keep55 .rdi (by decide),regs53,regs49,regs47,regs44,keep40 .rdi (by decide),nd] <;> rfl)
        (by rw [regs59,keep55 .rsi (by decide),regs53,regs49,regs47,regs44,keep40 .rsi (by decide),buf] <;> rfl)
        (by rw [regs59,keep55 .r11 (by decide),regs53,regs49,regs47,regs44,keep40 .r11 (by decide),tag] <;> rfl)
        (by rw [regs59,keep55 .r8 (by decide),regs53,regs49,regs47,regs44,keep40 .r8 (by decide),len] <;> rfl)
        (by rw [regs59,keep55 .r10 (by decide),regs53,regs49,regs47,regs44,keep40 .r10 (by decide),cut] <;> rfl)
        (by rw [regs59,v55] <;> rfl)
        (by rw [regs59,keep55 .r9 (by decide),regs53,regs49,regs47,regs44,keep40 .r9 (by decide),hi] <;> rw [endEq])
    have run59 := prepend ha H59 (loaded ha H59) (op := i59) rfl (by change 59 + 2 ≤ 95; decide) eq59 rfl rfl rfl (items := []) rfl last
    have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 4 ≤ 95; decide) eq55 rfl rfl rfl (items := []) rfl run59
    have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by change 53 + 2 ≤ 95; decide) eq53 rfl rfl rfl (items := []) rfl run55
    have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 4 ≤ 95; decide) eq49 rfl rfl rfl obs49 run53
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 2 ≤ 95; decide) eq47 rfl rfl rfl (items := []) rfl run49
    have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by change 44 + 3 ≤ 95; decide) eq44 rfl rfl rfl (items := []) rfl run47
    have run40 := prepend ha H40 (loaded ha H40) (op := i40) rfl (by change 40 + 4 ≤ 95; decide) eq40 rfl rfl rfl (items := []) rfl run44
    exact run40


private theorem beginSearch {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (flag : Nat) (tail : Log) (acc : List DataAccess) (start n : Nat)
    (fit : (start+228)+8*n ≤ total a) (aligned : start % 4 = 0)
    (offset : u32At m (base a+start) = 228)
    (yes : scan m a (start+228) n = true → Found e m a flag tail acc)
    (no : scan m a (start+228) n = false → ref m a = 0) :
    Begin e m a flag tail acc start n := by
  have cap := he.small
  intro s29 H29 nd buf tag len cut lo hi
  obtain ⟨s32,eq29⟩ : ∃ b, b = step i29 s29 := ⟨_,rfl⟩
  obtain ⟨H32,v29,regs29⟩ := i29Write H29 eq29
  obtain ⟨s34,eq32⟩ : ∃ b, b = step i32 s32 := ⟨_,rfl⟩
  obtain ⟨H34,regs32⟩ := jump32 ha H32 eq32 (False) (by
    rw [v29,lo,hi,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : start < 2^64),
      Nat.mod_eq_of_lt (by omega : start+228+8*n < 2^64)]
    apply Bool.eq_iff_iff.mpr
    simp <;> omega)
  change At e s34 34 e.cpu.mem at H34
  obtain ⟨s37,eq34⟩ : ∃ b, b = step i34 s34 := ⟨_,rfl⟩
  obtain ⟨H37,v34,keep34⟩ := i34Write H34 eq34
  have loc34 : s34.regs.get .rsi + s34.regs.get .rcx = addr (base a+start) := by
    rw [regs32,regs29,buf,lo,← BitVec.ofNat_add]
  have obs34 : accessOf i34 s34 = [⟨false,addr (base a+start),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i34,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr] using loc34
  rw [loc34,shortRead ha H34 _ _ (by have hf := he.recordFit;unfold Fits extent at hf;unfold Fits base;omega),offset] at v34
  obtain ⟨s40,eq37⟩ : ∃ b, b = step i37 s37 := ⟨_,rfl⟩
  obtain ⟨H40,v37,keep37⟩ := i37Write H37 eq37
  rw [v34,keep34 .rcx (by decide),regs32,regs29,lo,BitVec.add_comm,← BitVec.ofNat_add] at v37
  have last := loop he ha flag tail acc (start+228) n fit (by omega) yes no _ H40
      (by rw [keep37 .rdi (by decide),keep34 .rdi (by decide),regs32,regs29,nd] <;> rfl)
      (by rw [keep37 .rsi (by decide),keep34 .rsi (by decide),regs32,regs29,buf] <;> rfl)
      (by rw [keep37 .r11 (by decide),keep34 .r11 (by decide),regs32,regs29,tag] <;> rfl)
      (by rw [keep37 .r8 (by decide),keep34 .r8 (by decide),regs32,regs29,len] <;> rfl)
      (by rw [keep37 .r10 (by decide),keep34 .r10 (by decide),regs32,regs29,cut] <;> rfl)
      (by rw [v37] <;> rfl)
      (by rw [keep37 .r9 (by decide),keep34 .r9 (by decide),regs32,regs29,hi] <;> rfl)
  have run37 := prepend ha H37 (loaded ha H37) (op := i37) rfl (by change 37 + 3 ≤ 95; decide) eq37 rfl rfl rfl (items := []) rfl last
  have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 3 ≤ 95; decide) eq34 rfl rfl rfl obs34 run37
  have run32 := prepend ha H32 (loaded ha H32) (op := i32) rfl (by change 32 + 2 ≤ 95; decide) eq32 rfl rfl rfl (items := []) rfl run34
  have run29 := prepend ha H29 (loaded ha H29) (op := i29) rfl (by change 29 + 3 ≤ 95; decide) eq29 rfl rfl rfl (items := []) rfl run32
  exact run29

private theorem later {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (first : scan m a 236 a.first = true) :
    Found e m a 0 (secondPath e m a) (secondItems e m a) := by
  have b : Begin e m a 1 (hitPath e a) (hitItems e a) (mid a) a.second := by
    apply beginSearch he ha _ _ _ _ _ (by unfold total;omega) (layout he).2.2.2.1 he.data2
    · intro h
      apply succeed he ha
      simp only [ref,first,h,ite_true]
    · intro h
      simp only [ref,first,h,Bool.false_eq_true,ite_true,ite_false]
  intro s61 H61 nd buf tag len cut
  obtain ⟨s64,eq61⟩ : ∃ b, b = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H64,v61,regs61⟩ := i61Write H61 eq61
  obtain ⟨s66,eq64⟩ : ∃ b, b = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H66,regs64⟩ := jump64 ha H64 eq64 (False) (by
    rw [v61,tag];rfl)
  change At e s66 66 e.cpu.mem at H66
  obtain ⟨s72,eq66⟩ : ∃ b, b = step i66 s66 := ⟨_,rfl⟩
  obtain ⟨H72,v66,keep66⟩ := i66Write H66 eq66
  obtain ⟨s75,eq72⟩ : ∃ b, b = step i72 s72 := ⟨_,rfl⟩
  obtain ⟨H75,v72,keep72⟩ := i72Write H72 eq72
  obtain ⟨s78,eq75⟩ : ∃ b, b = step i75 s75 := ⟨_,rfl⟩
  obtain ⟨H78,v75,keep75⟩ := i75Write H75 eq75
  obtain ⟨s80,eq78⟩ : ∃ b, b = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H80,regs78⟩ := jump78 ha H78 eq78
  rw [keep66 .r10 (by decide),regs64,regs61,cut] at v72
  rw [keep72 .r8 (by decide),keep66 .r8 (by decide),regs64,regs61,len] at v75
  have last := b _ H80
      (by rw [regs78,keep75 .rdi (by decide),keep72 .rdi (by decide),keep66 .rdi (by decide),regs64,regs61,nd] <;> rfl)
      (by rw [regs78,keep75 .rsi (by decide),keep72 .rsi (by decide),keep66 .rsi (by decide),regs64,regs61,buf] <;> rfl)
      (by rw [regs78,keep75 .r11 (by decide),keep72 .r11 (by decide),v66] <;> rfl)
      (by rw [regs78,keep75 .r8 (by decide),keep72 .r8 (by decide),keep66 .r8 (by decide),regs64,regs61,len] <;> rfl)
      (by rw [regs78,keep75 .r10 (by decide),keep72 .r10 (by decide),keep66 .r10 (by decide),regs64,regs61,cut] <;> rfl)
      (by rw [regs78,keep75 .rcx (by decide),v72] <;> rfl)
      (by rw [regs78,v75] <;> rfl)
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by change 78 + 2 ≤ 95; decide) eq78 rfl rfl rfl (items := []) rfl last
  have run75 := prepend ha H75 (loaded ha H75) (op := i75) rfl (by change 75 + 3 ≤ 95; decide) eq75 rfl rfl rfl (items := []) rfl run78
  have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 3 ≤ 95; decide) eq72 rfl rfl rfl (items := []) rfl run75
  have run66 := prepend ha H66 (loaded ha H66) (op := i66) rfl (by change 66 + 6 ≤ 95; decide) eq66 rfl rfl rfl (items := []) rfl run72
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by change 64 + 2 ≤ 95; decide) eq64 rfl rfl rfl (items := []) rfl run66
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by change 61 + 3 ≤ 95; decide) eq61 rfl rfl rfl (items := []) rfl run64
  exact run61

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have cap := he.small
  have fit := layout he
  have b : Begin e m a 0 (secondPath e m a) (secondItems e m a) 8 a.first := by
    apply beginSearch he ha _ _ _ _ _ (by unfold total mid;omega) (by decide) he.data1
    · exact later he ha
    · intro h
      simp only [ref,h,Bool.false_eq_true,ite_false]
  have idx : s0.regs.get .rdi = addr a.index := ha.2.argValues 0 (by simp [argsList])
  have recPtr : s0.regs.get .rsi = addr a.record := ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,v0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rdi + 0#64 = addr (a.index) := by
    rw [idx,BitVec.add_zero]
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.index),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr] using loc0
  rw [loc0,H0.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.indexFit] at v0
  obtain ⟨s7,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H7,v3,keep3⟩ := i3Write H3 eq3
  have loc3 : s3.regs.get .rsi + addr 8 = addr (a.record+8) := by
    rw [keep0 .rsi (by decide),recPtr,← BitVec.ofNat_add]
  have obs3 : accessOf i3 s3 = [⟨false,addr (a.record+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr] using loc3
  rw [loc3,H3.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have hf := he.recordFit;unfold Fits extent at hf;unfold Fits ;omega),he.length] at v3
  obtain ⟨s11,eq7⟩ : ∃ b, b = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H11,v7,keep7⟩ := i7Write H7 eq7
  rw [keep3 .rsi (by decide),keep0 .rsi (by decide),recPtr,show 16#64 = addr 16 from rfl,← BitVec.ofNat_add] at v7
  change s11.regs.get .rsi = addr (base a) at v7
  obtain ⟨s15,eq11⟩ : ∃ b, b = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨H15,v11,regs11⟩ := i11Write H11 eq11
  obtain ⟨s17,eq15⟩ : ∃ b, b = step i15 s15 := ⟨_,rfl⟩
  obtain ⟨H17,regs15⟩ := jump15 ha H15 eq15 (False) (by
    rw [v11,keep7 .r8 (by decide),v3]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : total a < 2^64)]
    change total a < 8 ↔ False
    simp <;> omega)
  change At e s17 17 e.cpu.mem at H17
  obtain ⟨s19,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H19,v17,keep17⟩ := i17Write H17 eq17
  have loc17 : s17.regs.get .rsi + 0#64 = addr (base a) := by
    rw [regs15,regs11,v7,BitVec.add_zero]
  have obs17 : accessOf i17 s17 = [⟨false,addr (base a),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr] using loc17
  rw [loc17,shortRead ha H17 _ _ (by have hf := he.recordFit;unfold Fits extent at hf;unfold Fits base;omega),he.off1] at v17
  obtain ⟨s23,eq19⟩ : ∃ b, b = step i19 s19 := ⟨_,rfl⟩
  obtain ⟨H23,v19,keep19⟩ := i19Write H19 eq19
  have loc19 : s19.regs.get .rsi + addr 4 = addr (base a+4) := by
    rw [keep17 .rsi (by decide),regs15,regs11,v7,← BitVec.ofNat_add]
  have obs19 : accessOf i19 s19 = [⟨false,addr (base a+4),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i19,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    simpa [addr] using loc19
  rw [loc19,shortRead ha H19 _ _ (by have hf := he.recordFit;unfold Fits extent at hf;unfold Fits base;omega),he.off2] at v19
  obtain ⟨s26,eq23⟩ : ∃ b, b = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,v23,keep23⟩ := i23Write H23 eq23
  obtain ⟨s29,eq26⟩ : ∃ b, b = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H29,v26,keep26⟩ := i26Write H26 eq26
  rw [v19] at v23
  have last := b _ H29
      (by rw [keep26 .rdi (by decide),keep23 .rdi (by decide),keep19 .rdi (by decide),keep17 .rdi (by decide),regs15,regs11,keep7 .rdi (by decide),keep3 .rdi (by decide),v0] <;> rfl)
      (by rw [keep26 .rsi (by decide),keep23 .rsi (by decide),keep19 .rsi (by decide),keep17 .rsi (by decide),regs15,regs11,v7] <;> rfl)
      (by rw [v26] <;> rfl)
      (by rw [keep26 .r8 (by decide),keep23 .r8 (by decide),keep19 .r8 (by decide),keep17 .r8 (by decide),regs15,regs11,keep7 .r8 (by decide),v3] <;> rfl)
      (by rw [keep26 .r10 (by decide),keep23 .r10 (by decide),v19] <;> rfl)
      (by rw [keep26 .rcx (by decide),keep23 .rcx (by decide),keep19 .rcx (by decide),v17] <;> rfl)
      (by rw [keep26 .r9 (by decide),v23] <;> rfl)
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) rfl (by change 26 + 3 ≤ 95; decide) eq26 rfl rfl rfl (items := []) rfl last
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by change 23 + 3 ≤ 95; decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run19 := prepend ha H19 (loaded ha H19) (op := i19) rfl (by change 19 + 4 ≤ 95; decide) eq19 rfl rfl rfl obs19 run23
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 2 ≤ 95; decide) eq17 rfl rfl rfl obs17 run19
  have run15 := prepend ha H15 (loaded ha H15) (op := i15) rfl (by change 15 + 2 ≤ 95; decide) eq15 rfl rfl rfl (items := []) rfl run17
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 4 ≤ 95; decide) eq11 rfl rfl rfl (items := []) rfl run15
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) rfl (by change 7 + 4 ≤ 95; decide) eq7 rfl rfl rfl (items := []) rfl run11
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 4 ≤ 95; decide) eq3 rfl rfl rfl obs3 run7
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 95; decide) eq0 rfl rfl rfl obs0 run3
  exact run0


private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)




def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      x = ⟨false,addr a.index,8⟩ ∨ ∃ d n, d+n ≤ extent a ∧ x = ⟨false,addr (a.record+d),n⟩

theorem allowed (e : Env) (m : Memory) (a : Args) (_he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    simp [exitData] at hx
    exact hx.symm.imp_right Or.inl
  have recOk (d n : Nat) (fit : d+n ≤ extent a) (h : x = ⟨false,addr (a.record+d),n⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr ⟨d,n,fit,h⟩))
  have aux (tail : List DataAccess) (safe : x ∈ tail → okAccess e a x)
      (d n : Nat) (fit : d+8*n ≤ total a) (hx : x ∈ items e m a tail d n) :
      okAccess e a x := by
    induction n generalizing d with
    | zero => exact exit hx
    | succ n ih =>
      rw [items,List.mem_cons] at hx
      rcases hx with hx|hx
      · exact recOk (16+d) 8 (by unfold extent;omega) (by simpa only [base,Nat.add_assoc] using hx)
      · split at hx
        · exact safe hx
        · exact ih (d+8) (by omega) hx
  have limit : 464 ≤ total a := by unfold total mid;omega
  have second (hx : x ∈ secondItems e m a) : okAccess e a x := by
    rcases List.mem_cons.mp hx with hx|hx
    · exact recOk (16+mid a) 4 (by unfold extent total;omega) (by simpa only [base,Nat.add_assoc] using hx)
    · exact aux _ exit (mid a+228) a.second (by unfold total;omega) hx
  simp only [accesses,beginItems,List.mem_cons] at h
  rcases h with h|h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact recOk 8 8 (by unfold extent;omega) h
  · exact recOk 16 4 (by unfold extent;omega) h
  · exact recOk 20 4 (by unfold extent;omega) (by simpa only [base,Nat.add_assoc,Nat.reduceAdd] using h)
  · exact recOk 24 4 (by unfold extent;omega) (by simpa only [base,Nat.add_assoc,Nat.reduceAdd] using h)
  · exact aux _ second (8+228) a.first (by unfold total mid;omega) h

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e m a he x hraw with rfl | rfl | rfl | ⟨d,n,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (within_of_add he.indexFit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < n := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.recordFit (by omega : d+j < extent a))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




theorem lengthBound (e : Env) (m : Memory) (a : Args) (_he : Entry m a) :
    (trace e m a).length ≤ stepBound m a := by
  have aux (tail : Log) (cap : 4 ≤ tail.length) (d n : Nat) :
      (path e m a tail d n).length ≤ 7*n+3+tail.length := by
    induction n generalizing d with
    | zero => simp only [path,missPath,endLog,List.length_cons,List.length_nil]; omega
    | succ n ih =>
      have more := ih (d+8)
      rw [path]
      split <;> simp only [List.length_cons] <;> omega
  have hit : (hitPath e a).length = 7 := rfl
  have later := aux (hitPath e a) (by omega) (mid a+228) a.second
  have second : (secondPath e m a).length ≤ 7*a.second+20 := by
    simp only [secondPath,beginPath,List.length_cons]
    omega
  have cap : 4 ≤ (secondPath e m a).length := by
    simp only [secondPath,List.length_cons]
    omega
  have first := aux (secondPath e m a) cap (8+228) a.first
  simp only [trace,beginPath,stepBound,List.length_cons]
  omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := lengthBound e m a he
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,_,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := bound m a
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref m a)) he.outFits).trans
      (show (addr (ref m a)).toNat = ref m a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref m a) he q hq,ha.2.memory]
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


theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base)
    (hsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have nd : needle m₁ a = needle m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.index+j) = addr a.index + addr j from BitVec.ofNat_add ..]
    exact Or.inl (within_of_add he.indexFit hj)
  have val (d : Nat) (fit : d+8 ≤ total a) : value m₁ a d = value m₂ a d := by
    unfold value base
    rw [Nat.add_assoc]
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.record+(16+d)+j) = addr (a.record+(16+d)) + addr j from BitVec.ofNat_add ..]
    have hd : 16+d+8 ≤ extent a := by unfold extent;omega
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.recordFit (by omega : 16+d+j < extent a))
  constructor
  · have aux (l₁ l₂ : Log) (same : l₁ = l₂) (d n : Nat) (fit : d+8*n ≤ total a) :
        path e₁ m₁ a l₁ d n = path e₂ m₂ a l₂ d n := by
      subst l₁
      induction n generalizing d with
      | zero => simp only [path,missPath,hb,endLog]
      | succ n ih =>
        have next := ih (d+8) (by omega)
        simp only [path,nd,val d (by omega),next,hb,endLog]
    have hit : hitPath e₁ a = hitPath e₂ a := by simp only [hitPath,hb,endLog]
    have second : secondPath e₁ m₁ a = secondPath e₂ m₂ a := by
      have later := aux _ _ hit (mid a+228) a.second (by unfold total;omega)
      simp only [secondPath,beginPath,later,hb,endLog]
    have first := aux _ _ second (8+228) a.first (by unfold total mid;omega)
    simp only [trace,beginPath,first,hb,endLog]
  · have aux (l₁ l₂ : List DataAccess) (same : l₁ = l₂) (d n : Nat) (fit : d+8*n ≤ total a) :
        items e₁ m₁ a l₁ d n = items e₂ m₂ a l₂ d n := by
      subst l₁
      induction n generalizing d with
      | zero => simp only [items,missItems,hsp,exitData]
      | succ n ih =>
        have next := ih (d+8) (by omega)
        simp only [items,nd,val d (by omega),next,hsp,exitData]
    have hit : hitItems e₁ a = hitItems e₂ a := by simp only [hitItems,hsp,exitData]
    have second : secondItems e₁ m₁ a = secondItems e₂ m₂ a := by
      have later := aux _ _ hit (mid a+228) a.second (by unfold total;omega)
      simp only [secondItems,beginItems,later,hsp,exitData]
    have first := aux _ _ second (8+228) a.first (by unfold total mid;omega)
    simp only [accesses,beginItems,first,hsp,exitData]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub.1 hpub.2.2.2.2.2.1 hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.ProduceInSlashing.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub.1 hpub.2.2.2.2.2.1 hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038, 0x20080, 0x30000, 0, 0⟩
  let mem : Mem := ((((((mkCodeMem base (imageBytes)).write 0x20088 208).write 0x20089 1).write 0x20090 8).write 0x20094 236).write 0x20098 228).write 0x2017c 228
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.index)).set .rsi (addr args.record)).set .rdx
      (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20080 480 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.ProduceInSlashing
