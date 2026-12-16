import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenKnown
import LanternModels.X86_64.lantern_seen_knownImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SeenKnown

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenKnown Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_seen_known.bytes0


abbrev stepBound (_ : Memory) (a : Args) : Nat := 20*a.count+7



private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 32 }), 4⟩
private def atEnd : Instr := ⟨.jcc .ae 70, 2⟩
private def readKey : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi }), 3⟩
private def testKey : Instr := ⟨.bin .xor .q (.reg .r9) (.mem { base := some .rsi }), 3⟩
private def read8 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def test8 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def read16 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 16 }), 4⟩
private def test16 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def read24 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 24 }), 4⟩
private def test24 : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rsi, disp := 24 }), 4⟩
private def combine : Instr := ⟨.bin .or .q (.reg .r9) (.reg .r8), 3⟩
private def found : Instr := ⟨.jcc .e 36, 2⟩
private def shiftRow : Instr := ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rsi, disp := 40 }), 4⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def splitCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 48 }), 4⟩
private def leftSide : Instr := ⟨.jcc .b 8, 2⟩
private def atSplit : Instr := ⟨.jcc .e 12, 2⟩
private def shiftSecond : Instr := ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rsi, disp := 56 }), 4⟩
private def switchTable : Instr := ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩
private def againR : Instr := ⟨.jmp (.rel (-65)), 2⟩
private def againL : Instr := ⟨.jmp (.rel (-71)), 2⟩
private def againS : Instr := ⟨.jmp (.rel (-76)), 2⟩
private def absent : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, countCmp, [0x48, 0x3b, 0x46, 0x20]),
   (6, atEnd, [0x73, 0x46]),
   (8, readKey, [0x4c, 0x8b, 0x0f]),
   (11, testKey, [0x4c, 0x33, 0x0e]),
   (14, read8, [0x4c, 0x8b, 0x47, 0x08]),
   (18, test8, [0x4c, 0x33, 0x46, 0x08]),
   (22, combine, [0x4d, 0x09, 0xc1]),
   (25, read16, [0x4c, 0x8b, 0x47, 0x10]),
   (29, test16, [0x4c, 0x33, 0x46, 0x10]),
   (33, combine, [0x4d, 0x09, 0xc1]),
   (36, read24, [0x4c, 0x8b, 0x47, 0x18]),
   (40, test24, [0x4c, 0x33, 0x46, 0x18]),
   (44, combine, [0x4d, 0x09, 0xc1]),
   (47, found, [0x74, 0x24]),
   (49, bump, [0x48, 0x83, 0xc0, 0x01]),
   (53, splitCmp, [0x48, 0x3b, 0x46, 0x30]),
   (57, leftSide, [0x72, 0x08]),
   (59, atSplit, [0x74, 0x0c]),
   (61, shiftSecond, [0x48, 0x03, 0x7e, 0x38]),
   (65, againR, [0xeb, 0xbf]),
   (67, shiftRow, [0x48, 0x03, 0x7e, 0x28]),
   (71, againL, [0xeb, 0xb9]),
   (73, switchTable, [0x48, 0x89, 0xd7]),
   (76, againS, [0xeb, 0xb4]),
   (78, absent, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (85, publish, [0x48, 0x89, 0x01]),
   (88, zeroStatus, [0x31, 0xc0]),
   (90, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 91 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 => (regs g hg hc hd he8).trans (h.regs g hg hc hd he8),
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
def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    f.ms = none ∧ machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)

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
    (fits : i + op.len ≤ 91) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,live,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,live,abi,frame,?_,?_,?_⟩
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 91)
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
  obtain ⟨lf,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rdi ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,lf,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rcx = addr a.out :=
    (p.regs .rcx (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+85,publish),(e.base+88,zeroStatus),(e.base+90,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 85 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 85 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 90 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 78 e.cpu.mem) :
    Runs e a s missing ((e.base+78,absent)::endLog e) (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step absent s := ⟨_,rfl⟩
  have eq : b = (s.setReg .q .rax (addr missing)).setRip (s.rip+7) := by
    rw [hb,absent,step_mov_reg_imm .q .rax _ h.live]; rfl
  have B : At e b 85 e.cpu.mem := by
    rw [eq]
    refine h.same (len := 7) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have one : b.regs.get .rax = addr missing := by rw [eq,Cpu.setRip_regs,setReg_q_same]
  have tail := finish he ha b B missing one
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private theorem readStep {s : Cpu} (h : s.ms = none) :
    X86.step readKey s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem read8Step {s : Cpu} (h : s.ms = none) :
    X86.step read8 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,read8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem read16Step {s : Cpu} (h : s.ms = none) :
    X86.step read16 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,read16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem read24Step {s : Cpu} (h : s.ms = none) :
    X86.step read24 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,read24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem testKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step testKey s =
      let val := s.regs.get .r9 ^^^ (s.mem.readSize .q (s.regs.get .rsi))
      ((s.undefBit.2.setFlags (Flags.logic .q val s.undefBit.1 s.flags)).setReg .q .r9 val).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]

private theorem test8Step {s : Cpu} (h : s.ms = none) :
    X86.step test8 s =
      let val := s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi+8))
      ((s.undefBit.2.setFlags (Flags.logic .q val s.undefBit.1 s.flags)).setReg .q .r8 val).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,test8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]

private theorem test16Step {s : Cpu} (h : s.ms = none) :
    X86.step test16 s =
      let val := s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi+16))
      ((s.undefBit.2.setFlags (Flags.logic .q val s.undefBit.1 s.flags)).setReg .q .r8 val).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,test16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]

private theorem test24Step {s : Cpu} (h : s.ms = none) :
    X86.step test24 s =
      let val := s.regs.get .r8 ^^^ (s.mem.readSize .q (s.regs.get .rsi+24))
      ((s.undefBit.2.setFlags (Flags.logic .q val s.undefBit.1 s.flags)).setReg .q .r8 val).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,test24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]

private theorem combineStep {s : Cpu} (h : s.ms = none) :
    X86.step combine s =
      let val := s.regs.get .r9 ||| (s.regs.get .r8)
      ((s.undefBit.2.setFlags (Flags.logic .q val s.undefBit.1 s.flags)).setReg .q .r9 val).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,combine,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q]

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + 32)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private def moveLog (e : Env) (a : Args) (i : Nat) : Log :=
  (e.base+49,bump)::(e.base+53,splitCmp)::(e.base+57,leftSide)::
    (if i+1 < a.split then [(e.base+67,shiftRow),(e.base+71,againL)] else
     (e.base+59,atSplit)::(if i+1 = a.split then [(e.base+73,switchTable),(e.base+76,againS)]
                           else [(e.base+61,shiftSecond),(e.base+65,againR)]))

private def moveData (a : Args) (i : Nat) : List DataAccess :=
  ⟨false,addr (a.query+48),8⟩ ::
    (if i+1 < a.split then [⟨false,addr (a.query+40),8⟩] else
     if i+1 = a.split then [] else [⟨false,addr (a.query+56),8⟩])

private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+2,countCmp)::(e.base+6,atEnd)::(e.base+78,absent)::endLog e
  | i, n+1 =>
    (e.base+2,countCmp)::(e.base+6,atEnd)::(e.base+8,readKey)::(e.base+11,testKey)::(e.base+14,read8)::(e.base+18,test8)::(e.base+22,combine)::
      (e.base+25,read16)::(e.base+29,test16)::(e.base+33,combine)::
      (e.base+36,read24)::(e.base+40,test24)::(e.base+44,combine)::
      (e.base+47,found)::
      (if hit m a i then endLog e else
        moveLog e a i ++ path e m a (i+1) n)

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (a.query+32),8⟩ :: exitData e a
  | i, n+1 =>
    ⟨false,addr (a.query+32),8⟩ :: ⟨false,addr (atIndex a i),8⟩ :: ⟨false,addr a.query,8⟩ ::
      ⟨false,addr (atIndex a i + 8),8⟩ :: ⟨false,addr (a.query+8),8⟩ ::
      ⟨false,addr (atIndex a i + 16),8⟩ :: ⟨false,addr (a.query+16),8⟩ ::
      ⟨false,addr (atIndex a i + 24),8⟩ :: ⟨false,addr (a.query+24),8⟩ ::

      (if hit m a i then exitData e a else
        moveData a i ++ items e m a (i+1) n)

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 2 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    Runs e a s (search m a i n) (path e m a i n) (items e m a i n)

private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))

private theorem bumpStep {s b : Cpu} {e : Env} (h : At e s 49 e.cpu.mem)
    (hb : b = step bump s) :
    At e b 53 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 := by
  have live : Live s := h.live
  rw [hb,bump,step_add_reg_op .q .rax false (.imm 1) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]



private theorem splitCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step splitCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + 48)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,splitCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem shiftL {s b : Cpu} {e : Env} (h : At e s 67 e.cpu.mem)
    (hb : b = step shiftRow s) :
    At e b 71 e.cpu.mem ∧ b.regs.get .rdi = s.regs.get .rdi +
      s.mem.readSize .q (s.regs.get .rsi + 40) ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb,shiftRow,step_add_reg_op .q .rdi false _ live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset]

private theorem backL {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 71 e.cpu.mem) (ht : t = step againL s) :
    At e t 2 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-71) = e.base + addr 2 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-71)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨2,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,againL,step_jmp_rel (-71) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem moveL {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 67 e.cpu.mem) (ix : s.regs.get .rax = addr (i+1))
    (row : s.regs.get .rdi = addr (atIndex a i)) (test : i+1 < a.split) :
    Runs e a s (search m a (i+1) n)
      ((e.base+67,shiftRow)::(e.base+71,againL)::path e m a (i+1) n)
      (⟨false,addr (a.query+40),8⟩ :: items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step shiftRow s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step againL b := ⟨_,rfl⟩
  obtain ⟨B,moved,ixB⟩ := shiftL h hb
  have loc : s.regs.get .rsi + 40 = addr (a.query+40) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi+40) = addr a.stride := by
    rw [loc,h.memory,← he.strideEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+40) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have out : b.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [moved,row,val,← BitVec.ofNat_add,nextLeft a i test]
  have obs : accessOf shiftRow s = [⟨false,addr (a.query+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,shiftRow,Ea.addr,Ea.offset]
    exact loc
  obtain ⟨T,regs⟩ := backL ha B ht
  have u := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl
    (next t T (by rw [regs,ixB,ix]) (by rw [regs,out]))
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs u

private theorem shiftR {s b : Cpu} {e : Env} (h : At e s 61 e.cpu.mem)
    (hb : b = step shiftSecond s) :
    At e b 65 e.cpu.mem ∧ b.regs.get .rdi = s.regs.get .rdi +
      s.mem.readSize .q (s.regs.get .rsi + 56) ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb,shiftSecond,step_add_reg_op .q .rdi false _ live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset]

private theorem backR {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 65 e.cpu.mem) (ht : t = step againR s) :
    At e t 2 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-65) = e.base + addr 2 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-65)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨2,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,againR,step_jmp_rel (-65) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem moveR {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 61 e.cpu.mem) (ix : s.regs.get .rax = addr (i+1))
    (row : s.regs.get .rdi = addr (atIndex a i)) (test : a.split < i+1) :
    Runs e a s (search m a (i+1) n)
      ((e.base+61,shiftSecond)::(e.base+65,againR)::path e m a (i+1) n)
      (⟨false,addr (a.query+56),8⟩ :: items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step shiftSecond s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step againR b := ⟨_,rfl⟩
  obtain ⟨B,moved,ixB⟩ := shiftR h hb
  have loc : s.regs.get .rsi + 56 = addr (a.query+56) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi+56) = addr a.stride₂ := by
    rw [loc,h.memory,← he.strideEq₂]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+56) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have out : b.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [moved,row,val,← BitVec.ofNat_add,nextRight a i test]
  have obs : accessOf shiftSecond s = [⟨false,addr (a.query+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,shiftSecond,Ea.addr,Ea.offset]
    exact loc
  obtain ⟨T,regs⟩ := backR ha B ht
  have u := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl
    (next t T (by rw [regs,ixB,ix]) (by rw [regs,out]))
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs u

private theorem backS {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 76 e.cpu.mem) (ht : t = step againS s) :
    At e t 2 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-76) = e.base + addr 2 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-76)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨2,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,againS,step_jmp_rel (-76) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem moveS {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 73 e.cpu.mem) (ix : s.regs.get .rax = addr (i+1))
    (test : i+1 = a.split) :
    Runs e a s (search m a (i+1) n)
      ((e.base+73,switchTable)::(e.base+76,againS)::path e m a (i+1) n)
      (items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step switchTable s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step againS b := ⟨_,rfl⟩
  have stepEq : b = (s.setReg .q .rdi (s.regs.get .rdx)).setRip (s.rip+3) := by
    rw [hb]
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,switchTable,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand]
    <;> rfl
  have B : At e b 76 e.cpu.mem := by
    rw [stepEq]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  have ixB : b.regs.get .rax = s.regs.get .rax := by rw [stepEq]; rfl
  have out : b.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [stepEq,Cpu.setRip_regs,setReg_q_same,nextStart a i test]
    exact (h.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  have obs : accessOf switchTable s = [] := rfl
  obtain ⟨T,regs⟩ := backS ha B ht
  have u := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl
    (next t T (by rw [regs,ixB,ix]) (by rw [regs,out]))
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs u

private theorem take57 {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} (h : At e s 57 e.cpu.mem) (ht : t = step leftSide s)
    (p : Prop) [Decidable p] (flag : Cc.b.eval s.flags = decide p) :
    At e t (if p then 67 else 59) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 59 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 8 = e.base + addr 67 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 8) = true := by
    rw [jump]; exact ((loaded ha h).2 ⟨67,by rw [bodySize]; decide⟩).1
  rw [ht,leftSide,step_jcc .b _ h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
  rw [jump,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,by trivial,by trivial⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem take59 {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} (h : At e s 59 e.cpu.mem) (ht : t = step atSplit s)
    (p : Prop) [Decidable p] (flag : Cc.e.eval s.flags = decide p) :
    At e t (if p then 73 else 61) e.cpu.mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 61 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 12 = e.base + addr 73 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 12) = true := by
    rw [jump]; exact ((loaded ha h).2 ⟨73,by rw [bodySize]; decide⟩).1
  rw [ht,atSplit,step_jcc .e _ h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
  rw [jump,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,by trivial,by trivial⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 49 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) :
    Runs e a s (search m a (i+1) n)
      (moveLog e a i ++ path e m a (i+1) n)
      (moveData a i ++ items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step bump s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step splitCmp b := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step leftSide c := ⟨_,rfl⟩
  obtain ⟨B,ixB⟩ := bumpStep h hb
  have idx : b.regs.get .rax = addr (i+1) := by rw [ixB,ix]; exact (BitVec.ofNat_add ..).symm
  have C : At e c 57 e.cpu.mem := by
    rw [hc,splitCmpStep B.live]
    exact B.same (len := 4) B.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have loc : b.regs.get .rsi + 48 = addr (a.query+48) := by
    rw [query ha B]; exact (BitVec.ofNat_add ..).symm
  have val : b.mem.readSize .q (b.regs.get .rsi+48) = addr a.split := by
    rw [loc,B.memory,← he.splitEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+48) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : c.flags = Flags.sub .q (addr (i+1)) (addr a.split) b.flags := by
    rw [hc,splitCmpStep B.live,idx,val]; rfl
  have bound := countBound he
  have sl := he.splitLe
  have below : Cc.b.eval c.flags = decide (i+1 < a.split) := by
    rw [flag,ccBelow]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64),
      Nat.mod_eq_of_lt (by omega : a.split < 2^64)]
  obtain ⟨T,regs,flags⟩ := take57 ha C ht _ below
  have ixT : t.regs.get .rax = addr (i+1) := by rw [regs,hc,splitCmpStep B.live]; exact idx
  have rowT : t.regs.get .rdi = addr (atIndex a i) := by
    rw [regs,hc,splitCmpStep B.live]
    change b.regs.get .rdi = _
    rw [hb,bump,step_add_reg_op .q .rax false (.imm 1) (show Live s from h.live) rfl]
    exact row
  have obs : accessOf splitCmp b = [⟨false,addr (a.query+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,splitCmp,Ea.addr,Ea.offset]
    exact loc
  have rest : Runs e a t (search m a (i+1) n)
      ((moveLog e a i).drop 3 ++ path e m a (i+1) n)
      ((moveData a i).drop 1 ++ items e m a (i+1) n) := by
    simp only [moveLog,moveData,List.drop_succ_cons,List.drop_zero]
    by_cases l : i+1 < a.split
    · simp only [ite_eq_left l] at T ⊢
      exact moveL he ha i n next t T ixT rowT l
    simp only [ite_eq_right l] at T ⊢
    obtain ⟨u,hu⟩ : ∃ u, u = step atSplit t := ⟨_,rfl⟩
    have eq : Cc.e.eval t.flags = decide (i+1 = a.split) := by
      rw [flags,flag,cc_eq]
      have same : addr (i+1) = addr a.split ↔ i+1 = a.split := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.split < 2^64)]
      simp only [same]
    obtain ⟨U,regU,_⟩ := take59 ha T hu _ eq
    by_cases z : i+1 = a.split
    · simp only [ite_eq_left z] at U ⊢
      exact prepend ha T (loaded ha T) rfl (by decide) hu rfl rfl rfl (items := []) rfl
        (moveS ha i n next u U (by rw [regU,ixT]) z)
    · simp only [ite_eq_right z] at U ⊢
      exact prepend ha T (loaded ha T) rfl (by decide) hu rfl rfl rfl (items := []) rfl
        (moveR he ha i n next u U (by rw [regU,ixT]) (by rw [regU,rowT]) (by omega))
  have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
  have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl obs u
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl v

private theorem compare24 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (c₀ : Cpu) (C₀ : At e c₀ 36 e.cpu.mem) (ix : c₀.regs.get .rax = addr i)
    (saved : c₀.regs.get .rdi = addr (atIndex a i))
    (tag : c₀.regs.get .r9 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16)))) :
    Runs e a c₀ (search m a i (n+1))
      ((e.base+36,read24)::(e.base+40,test24)::(e.base+44,combine)::
      (e.base+47,found)::
       (if hit m a i then endLog e else
        moveLog e a i ++ path e m a (i+1) n))
      (⟨false,addr (atIndex a i + 24),8⟩ :: ⟨false,addr (a.query+24),8⟩ ::

       (if hit m a i then exitData e a else moveData a i ++ items e m a (i+1) n)) := by
  obtain ⟨c₁,hc₁⟩ : ∃ c₁, c₁ = step read24 c₀ := ⟨_,rfl⟩
  obtain ⟨c₂,hc₂⟩ : ∃ c₂, c₂ = step test24 c₁ := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step combine c₂ := ⟨_,rfl⟩
  have C₁ : At e c₁ 40 e.cpu.mem := by
    rw [hc₁,read24Step C₀.live]
    refine C₀.same (len := 4) C₀.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C₂ : At e c₂ 44 e.cpu.mem := by
    rw [hc₂,test24Step C₁.live]
    refine C₁.same (len := 4) C₁.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 47 e.cpu.mem := by
    rw [hc,combineStep C₂.live]
    refine C₂.same (len := 3) C₂.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have z : c₀.mem.readSize .q (c₀.regs.get .rdi+24) = addr (u64At m (atIndex a i+24)) := by
    rw [saved,C₀.memory,show addr (atIndex a i)+24 = addr (atIndex a i+24) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by
      have := fitAt he lt; unfold Fits at this ⊢; omega)
  have y : c₁.mem.readSize .q (c₁.regs.get .rsi+24) = addr (u64At m (a.query+24)) := by
    rw [query ha C₁,C₁.memory,show addr a.query+24 = addr (a.query+24) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit;unfold Fits at this ⊢;omega)
  have key : c₂.regs.get .r9 = c₀.regs.get .r9 := by
    rw [hc₂,test24Step C₁.live,hc₁,read24Step C₀.live]; rfl
  have state : c₂.regs.get .r8 = addr (u64At m (atIndex a i+24)) ^^^ addr (u64At m (a.query+24)) := by
    rw [hc₂,test24Step C₁.live,y,hc₁,read24Step C₀.live,z]; rfl
  have obsS : accessOf read24 c₀ = [⟨false,addr (atIndex a i + 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,read24,Ea.addr,Ea.offset,saved,BitVec.ofNat_add]
  have obsQ : accessOf test24 c₁ = [⟨false,addr (a.query+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,test24,Ea.addr,Ea.offset,query ha C₁,BitVec.ofNat_add]
  obtain ⟨t,ht⟩ : ∃ t, t = step found c := ⟨_,rfl⟩
  have flag : Cc.e.eval c.flags = decide (hit m a i) := by
    rw [hc,combineStep C₂.live,key,tag,state]
    change Cc.e.eval (Flags.logic .q (mismatch m a i) _ _) = _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact hit_iff m a i
  have fall : c.rip + addr 2 = e.base + addr 49 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 36 = e.base + addr 85 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 36) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨85,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if hit m a i then e.base+addr 85 else e.base+addr 49} := by
    rw [ht,found,step_jcc .e _ C.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if hit m a i then 85 else 49) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp
  have ixT : t.regs.get .rax = addr i := by rw [eq,hc,combineStep C₂.live,hc₂,test24Step C₁.live,hc₁,read24Step C₀.live]; exact ix
  have rowT : t.regs.get .rdi = addr (atIndex a i) := by rw [eq,hc,combineStep C₂.live,hc₂,test24Step C₁.live,hc₁,read24Step C₀.live]; exact saved
  rw [more]
  by_cases foundKey : hit m a i
  · simp only [ite_eq_left foundKey] at T ⊢
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl (finish he ha t T i ixT)
    have u₂ := prepend ha C₂ (loaded ha C₂) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
    have u₁ := prepend ha C₁ (loaded ha C₁) rfl (by decide) hc₂ rfl rfl rfl obsQ u₂
    have u₀ := prepend ha C₀ (loaded ha C₀) rfl (by decide) hc₁ rfl rfl rfl obsS u₁
    exact u₀
  · simp only [ite_eq_right foundKey] at T ⊢
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl
      (advance he ha i n lt next t T ixT rowT)
    have u₂ := prepend ha C₂ (loaded ha C₂) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
    have u₁ := prepend ha C₁ (loaded ha C₁) rfl (by decide) hc₂ rfl rfl rfl obsQ u₂
    have u₀ := prepend ha C₀ (loaded ha C₀) rfl (by decide) hc₁ rfl rfl rfl obsS u₁
    exact u₀


private theorem compare16 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (c₀ : Cpu) (C₀ : At e c₀ 25 e.cpu.mem) (ix : c₀.regs.get .rax = addr i)
    (saved : c₀.regs.get .rdi = addr (atIndex a i))
    (tag : c₀.regs.get .r9 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8)))) :
    Runs e a c₀ (search m a i (n+1))
      ((e.base+25,read16)::(e.base+29,test16)::(e.base+33,combine)::
      (e.base+36,read24)::(e.base+40,test24)::(e.base+44,combine)::
      (e.base+47,found)::
       (if hit m a i then endLog e else
        moveLog e a i ++ path e m a (i+1) n))
      (⟨false,addr (atIndex a i + 16),8⟩ :: ⟨false,addr (a.query+16),8⟩ ::
      ⟨false,addr (atIndex a i + 24),8⟩ :: ⟨false,addr (a.query+24),8⟩ ::

       (if hit m a i then exitData e a else moveData a i ++ items e m a (i+1) n)) := by
  obtain ⟨c₁,hc₁⟩ : ∃ c₁, c₁ = step read16 c₀ := ⟨_,rfl⟩
  obtain ⟨c₂,hc₂⟩ : ∃ c₂, c₂ = step test16 c₁ := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step combine c₂ := ⟨_,rfl⟩
  have C₁ : At e c₁ 29 e.cpu.mem := by
    rw [hc₁,read16Step C₀.live]
    refine C₀.same (len := 4) C₀.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C₂ : At e c₂ 33 e.cpu.mem := by
    rw [hc₂,test16Step C₁.live]
    refine C₁.same (len := 4) C₁.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 36 e.cpu.mem := by
    rw [hc,combineStep C₂.live]
    refine C₂.same (len := 3) C₂.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have z : c₀.mem.readSize .q (c₀.regs.get .rdi+16) = addr (u64At m (atIndex a i+16)) := by
    rw [saved,C₀.memory,show addr (atIndex a i)+16 = addr (atIndex a i+16) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by
      have := fitAt he lt; unfold Fits at this ⊢; omega)
  have y : c₁.mem.readSize .q (c₁.regs.get .rsi+16) = addr (u64At m (a.query+16)) := by
    rw [query ha C₁,C₁.memory,show addr a.query+16 = addr (a.query+16) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit;unfold Fits at this ⊢;omega)
  have key : c₂.regs.get .r9 = c₀.regs.get .r9 := by
    rw [hc₂,test16Step C₁.live,hc₁,read16Step C₀.live]; rfl
  have state : c₂.regs.get .r8 = addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16)) := by
    rw [hc₂,test16Step C₁.live,y,hc₁,read16Step C₀.live,z]; rfl
  have obsS : accessOf read16 c₀ = [⟨false,addr (atIndex a i + 16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,read16,Ea.addr,Ea.offset,saved,BitVec.ofNat_add]
  have obsQ : accessOf test16 c₁ = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,test16,Ea.addr,Ea.offset,query ha C₁,BitVec.ofNat_add]
  have ixC : c.regs.get .rax = addr i := by rw [hc,combineStep C₂.live,hc₂,test16Step C₁.live,hc₁,read16Step C₀.live];exact ix
  have rowC : c.regs.get .rdi = addr (atIndex a i) := by rw [hc,combineStep C₂.live,hc₂,test16Step C₁.live,hc₁,read16Step C₀.live];exact saved
  have tagC : c.regs.get .r9 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) |||
      (addr (u64At m (atIndex a i+16)) ^^^ addr (u64At m (a.query+16))) := by
    rw [hc,combineStep C₂.live,key,tag,state];rfl
  have u := compare24 he ha i n lt next c C ixC rowC tagC
  have u₂ := prepend ha C₂ (loaded ha C₂) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  have u₁ := prepend ha C₁ (loaded ha C₁) rfl (by decide) hc₂ rfl rfl rfl obsQ u₂
  exact prepend ha C₀ (loaded ha C₀) rfl (by decide) hc₁ rfl rfl rfl obsS u₁

private theorem compare8 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (c₀ : Cpu) (C₀ : At e c₀ 14 e.cpu.mem) (ix : c₀.regs.get .rax = addr i)
    (saved : c₀.regs.get .rdi = addr (atIndex a i))
    (tag : c₀.regs.get .r9 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0)))) :
    Runs e a c₀ (search m a i (n+1))
      ((e.base+14,read8)::(e.base+18,test8)::(e.base+22,combine)::
      (e.base+25,read16)::(e.base+29,test16)::(e.base+33,combine)::
      (e.base+36,read24)::(e.base+40,test24)::(e.base+44,combine)::
      (e.base+47,found)::
       (if hit m a i then endLog e else
        moveLog e a i ++ path e m a (i+1) n))
      (⟨false,addr (atIndex a i + 8),8⟩ :: ⟨false,addr (a.query+8),8⟩ ::
      ⟨false,addr (atIndex a i + 16),8⟩ :: ⟨false,addr (a.query+16),8⟩ ::
      ⟨false,addr (atIndex a i + 24),8⟩ :: ⟨false,addr (a.query+24),8⟩ ::

       (if hit m a i then exitData e a else moveData a i ++ items e m a (i+1) n)) := by
  obtain ⟨c₁,hc₁⟩ : ∃ c₁, c₁ = step read8 c₀ := ⟨_,rfl⟩
  obtain ⟨c₂,hc₂⟩ : ∃ c₂, c₂ = step test8 c₁ := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step combine c₂ := ⟨_,rfl⟩
  have C₁ : At e c₁ 18 e.cpu.mem := by
    rw [hc₁,read8Step C₀.live]
    refine C₀.same (len := 4) C₀.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C₂ : At e c₂ 22 e.cpu.mem := by
    rw [hc₂,test8Step C₁.live]
    refine C₁.same (len := 4) C₁.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 25 e.cpu.mem := by
    rw [hc,combineStep C₂.live]
    refine C₂.same (len := 3) C₂.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have z : c₀.mem.readSize .q (c₀.regs.get .rdi+8) = addr (u64At m (atIndex a i+8)) := by
    rw [saved,C₀.memory,show addr (atIndex a i)+8 = addr (atIndex a i+8) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by
      have := fitAt he lt; unfold Fits at this ⊢; omega)
  have y : c₁.mem.readSize .q (c₁.regs.get .rsi+8) = addr (u64At m (a.query+8)) := by
    rw [query ha C₁,C₁.memory,show addr a.query+8 = addr (a.query+8) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit;unfold Fits at this ⊢;omega)
  have key : c₂.regs.get .r9 = c₀.regs.get .r9 := by
    rw [hc₂,test8Step C₁.live,hc₁,read8Step C₀.live]; rfl
  have state : c₂.regs.get .r8 = addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8)) := by
    rw [hc₂,test8Step C₁.live,y,hc₁,read8Step C₀.live,z]; rfl
  have obsS : accessOf read8 c₀ = [⟨false,addr (atIndex a i + 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,read8,Ea.addr,Ea.offset,saved,BitVec.ofNat_add]
  have obsQ : accessOf test8 c₁ = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,test8,Ea.addr,Ea.offset,query ha C₁,BitVec.ofNat_add]
  have ixC : c.regs.get .rax = addr i := by rw [hc,combineStep C₂.live,hc₂,test8Step C₁.live,hc₁,read8Step C₀.live];exact ix
  have rowC : c.regs.get .rdi = addr (atIndex a i) := by rw [hc,combineStep C₂.live,hc₂,test8Step C₁.live,hc₁,read8Step C₀.live];exact saved
  have tagC : c.regs.get .r9 = (addr (u64At m (atIndex a i+0)) ^^^ addr (u64At m (a.query+0))) |||
      (addr (u64At m (atIndex a i+8)) ^^^ addr (u64At m (a.query+8))) := by
    rw [hc,combineStep C₂.live,key,tag,state];rfl
  have u := compare16 he ha i n lt next c C ixC rowC tagC
  have u₂ := prepend ha C₂ (loaded ha C₂) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  have u₁ := prepend ha C₁ (loaded ha C₁) rfl (by decide) hc₂ rfl rfl rfl obsQ u₂
  exact prepend ha C₀ (loaded ha C₀) rfl (by decide) hc₁ rfl rfl rfl obsS u₁

private theorem compare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 8 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) :
    Runs e a s (search m a i (n+1))
      ((e.base+8,readKey)::(e.base+11,testKey)::(e.base+14,read8)::(e.base+18,test8)::(e.base+22,combine)::
      (e.base+25,read16)::(e.base+29,test16)::(e.base+33,combine)::
      (e.base+36,read24)::(e.base+40,test24)::(e.base+44,combine)::
      (e.base+47,found)::
       (if hit m a i then endLog e else
        moveLog e a i ++ path e m a (i+1) n))
      (⟨false,addr (atIndex a i),8⟩ :: ⟨false,addr a.query,8⟩ ::
      ⟨false,addr (atIndex a i + 8),8⟩ :: ⟨false,addr (a.query+8),8⟩ ::
      ⟨false,addr (atIndex a i + 16),8⟩ :: ⟨false,addr (a.query+16),8⟩ ::
      ⟨false,addr (atIndex a i + 24),8⟩ :: ⟨false,addr (a.query+24),8⟩ ::

       (if hit m a i then exitData e a else moveData a i ++ items e m a (i+1) n)) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step readKey s := ⟨_,rfl⟩
  obtain ⟨c₀,hc₀⟩ : ∃ c₀, c₀ = step testKey b := ⟨_,rfl⟩
  have B : At e b 11 e.cpu.mem := by
    rw [hb,readStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have C₀ : At e c₀ 14 e.cpu.mem := by
    rw [hc₀,testKeyStep B.live]
    refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have x : b.regs.get .r9 = addr (u64At m (atIndex a i)) := by
    rw [hb,readStep h.live,Cpu.setRip_regs,setReg_q_same,row,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by
      have := fitAt he lt; unfold Fits at this ⊢; omega)
  have y : b.mem.readSize .q (b.regs.get .rsi) = addr (u64At m a.query) := by
    rw [query ha B,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits a.query 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have saved : c₀.regs.get .rdi = addr (atIndex a i) := by
    rw [hc₀,testKeyStep B.live,hb,readStep h.live]; exact row
  have tag : c₀.regs.get .r9 = addr (u64At m (atIndex a i)) ^^^ addr (u64At m a.query) := by
    rw [hc₀,testKeyStep B.live,x,y]; rfl
  have obs : accessOf readKey s = [⟨false,addr (atIndex a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readKey,Ea.addr,Ea.offset,row]
  have obs' : accessOf testKey b = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testKey,Ea.addr,Ea.offset,query ha B]
  have idx : c₀.regs.get .rax = addr i := by rw [hc₀,testKeyStep B.live,hb,readStep h.live]; exact ix
  have w := compare8 he ha i n lt next c₀ C₀ idx saved tag
  have v := prepend ha B (loaded ha B) rfl (by decide) hc₀ rfl rfl rfl obs' w
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs v

private theorem checkCount {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (le : i ≤ a.count) (s b t : Cpu) (h : At e s 2 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (hb : b = step countCmp s) (ht : t = step atEnd b) :
    At e b 6 e.cpu.mem ∧ At e t (if a.count ≤ i then 78 else 8) e.cpu.mem ∧
    t.regs = s.regs ∧ accessOf countCmp s = [⟨false,addr (a.query+32),8⟩] := by
  have B : At e b 6 e.cpu.mem := by
    rw [hb,countCmpStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rsi + 32 = addr (a.query+32) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi+32) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+32) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ae.eval b.flags = decide (a.count ≤ i) := by
    rw [hb,countCmpStep h.live,ix,val]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    have bound := countBound he
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.not_lt,decide_eq_true_eq]
  have fall : b.rip + addr 2 = e.base + addr 8 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 70 = e.base + addr 78 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 70) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨78,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ i then e.base+addr 78 else e.base+addr 8} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ i then 78 else 8) e.cpu.mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  refine ⟨B,T,?_,?_⟩
  · rw [eq,hb,countCmpStep h.live]; rfl
  · simp [accessOf,dataAccesses,operandAccess,countCmp,Ea.addr,Ea.offset]
    exact loc

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s h ix row
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,_,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_left (by omega : a.count ≤ i)] at T
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (miss he ha t T)
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  | succ n ih =>
    intro s h ix row
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at T
    have rest := compare he ha i n (by omega) (ih (i+1) (by omega)) t T (by rw [regs,ix]) (by rw [regs,row])
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
    rw [path,items]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,zeroStatus) :: path e m a 0 a.count

def accesses (e : Env) (m : Memory) (a : Args) := items e m a 0 a.count

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus e.cpu := ⟨_,rfl⟩
  obtain ⟨B,zero⟩ := zeroed h hb
  have row : b.regs.get .rdi = addr (atIndex a 0) := by
    obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 e.cpu h.live
    rw [hb,show (step zeroStatus e.cpu).regs.get .rdi = e.cpu.regs.get .rdi from regs .rdi (by decide)]
    rw [firstIndex he]
    exact ha.2.argValues 0 (by simp [argsList])
  have tail := loop he ha a.count 0 (Nat.zero_add _) b B zero row
  rw [ref_eq]
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



theorem allowed (e : Env) (m : Memory) (a : Args)
    (k d : Nat) (fit : d+k ≤ a.count) (x : DataAccess) (h : x ∈ items e m a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ i j, i < a.count ∧ j+8 ≤ 32 ∧ x = ⟨false,addr (atIndex a i+j),8⟩) ∨
      ∃ j, j+8 ≤ 64 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  induction k generalizing d with
  | zero =>
    rw [items,List.mem_cons] at h
    rcases h with h|h
    · exact Or.inr (Or.inr (Or.inr ⟨32,by decide,h⟩))
    · exact (exit h).imp_right Or.inl
  | succ k ih =>
    rw [items,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons] at h
    rcases h with h|h|h|h|h|h|h|h|h|h
    · exact Or.inr (Or.inr (Or.inr ⟨32,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨d,0,by omega,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨d,8,by omega,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨d,16,by omega,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨16,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨d,24,by omega,by decide,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨24,by decide,h⟩))
    · split at h
      · exact (exit h).imp_right Or.inl
      · rcases List.mem_append.mp h with h|h
        · refine Or.inr (Or.inr (Or.inr ?_))
          rw [moveData,List.mem_cons] at h
          rcases h with h|h
          · exact ⟨48,by decide,h⟩
          split at h
          · exact ⟨40,by decide,List.mem_singleton.mp h⟩
          split at h
          · contradiction
          · exact ⟨56,by decide,List.mem_singleton.mp h⟩
        · exact ih (d+1) (by omega) h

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


  rcases allowed e m a a.count 0 (by omega) x hraw with rfl | rfl | ⟨i,d,hi,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl ⟨i,hi,by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add (fitAt he hi) (by omega : d+j < 32)⟩
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 64))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 20*n+6 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    rw [path]
    split
    · simp [endLog]; omega
    · have bound : (moveLog e a i).length ≤ 6 := by
        unfold moveLog
        split
        · simp
        · split <;> simp
      simp only [List.length_cons,List.length_append]
      have := ih (i+1)
      omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (pathSize e m a a.count 0)
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,_,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by rw [ref_eq];exact searchBound he 0 a.count (Nat.zero_add _)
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


theorem samePathAt {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (baseEq : e₁.base = e₂.base) (spEq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by


  have agree (i : Nat) (lt : i < a.count) : hit m₁ a i ↔ hit m₂ a i := by
    have fields (p n d : Nat) (ok : d+8 ≤ n) (fit : Fits p n)
        (region : ∀ q, Within p n q → contract.readable m₁ a q) :
        u64At m₁ (p+d) = u64At m₂ (p+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      rw [show addr (p+d+j) = addr (p+d) + addr j from BitVec.ofNat_add ..]
      rw [← BitVec.ofNat_add,Nat.add_assoc,BitVec.ofNat_add]
      exact region _ (within_of_add fit (by omega : d+j < n))
    have col (d : Nat) (ok : d+8 ≤ 32) :
        u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) := by
      exact fields (atIndex a i) 32 d ok (fitAt he lt) (fun _ h => Or.inl ⟨i,lt,h⟩)
    have key (d : Nat) (ok : d+8 ≤ 64) := fields a.query _ d ok he.queryFit (fun _ h => Or.inr h)
    unfold hit
    rw [col 8 (by decide),col 16 (by decide),col 24 (by decide),
        key 8 (by decide),key 16 (by decide),key 24 (by decide)]
    have r0 := col 0 (by decide)
    have k0 := key 0 (by decide)
    simp only [Nat.add_zero] at r0 k0
    rw [r0,k0]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,moveLog,endLog,exitData,baseEq,spEq]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [path,items,moveLog,endLog,exitData,baseEq,spEq,eq,same.1,same.2,and_self]
  have all := aux a.count 0 (by omega)
  exact ⟨by simp only [trace,baseEq,all.1],all.2⟩


theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a :=
  samePathAt he hp.1 hp.2.2.2.2.2.1 hm

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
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

abbrev ControlTrace : Prop := Lantern.Reference.SeenKnown.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x20038, 0x30000, 0, 0, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.second)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬((∃ i, i < 0 ∧ Within (atIndex args i) 32 p) ∨ Within 0x22000 64 p)
        simp only [Nat.not_lt_zero,false_and,exists_false, false_or]; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.SeenKnown
