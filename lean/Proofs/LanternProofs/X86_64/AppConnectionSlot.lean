import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppConnectionSlot
import LanternModels.X86_64.lantern_app_api_slotImage
import LanternModels.X86_64.lantern_app_met_slotImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppConnectionSlot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppConnectionSlot Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec .api

theorem metbytes0 : lantern_app_met_slot.bytes0.data = lantern_app_api_slot.bytes0.data := by decide

abbrev imageBytes := lantern_app_api_slot.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 17



private def handle : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private def toHigh : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 32), 4⟩
private def toLow : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩
private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def atEnd : Instr := ⟨.jcc .ae 27, 2⟩
private def product : Instr := ⟨.imulr .q .rax (.mem { base := some .rsi, disp := 16 }) none, 5⟩
private def shiftRow : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩
private def readKey : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def generationShift : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩
private def testKey : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩
private def outdated : Instr := ⟨.jcc .ne 7, 2⟩
private def testState : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 8 }) (.imm 0), 5⟩
private def active : Instr := ⟨.jcc .ne 7, 2⟩
private def absent : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, handle, [0x48, 0x8b, 0x06]),
   (3, toHigh, [0x48, 0xc1, 0xe0, 0x20]),
   (7, toLow, [0x48, 0xc1, 0xe8, 0x20]),
   (11, countCmp, [0x48, 0x3b, 0x46, 0x08]),
   (15, atEnd, [0x73, 0x1b]),
   (17, product, [0x48, 0x0f, 0xaf, 0x46, 0x10]),
   (22, shiftRow, [0x48, 0x01, 0xc7]),
   (25, readKey, [0x48, 0x8b, 0x0e]),
   (28, generationShift, [0x48, 0xc1, 0xe9, 0x20]),
   (32, testKey, [0x48, 0x3b, 0x0f]),
   (35, outdated, [0x75, 0x07]),
   (37, testState, [0x48, 0x83, 0x7f, 0x08, 0x00]),
   (42, active, [0x75, 0x07]),
   (44, absent, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (51, publish, [0x48, 0x89, 0x02]),
   (54, zeroStatus, [0x31, 0xc0]),
   (56, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 57 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)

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
    (fits : i + op.len ≤ 57) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 57)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdi := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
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

private theorem setFlag {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rdx = addr a.out :=
    (p.regs .rdx (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+51,publish),(e.base+54,zeroStatus),(e.base+56,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 51 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 51 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 56 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 44 e.cpu.mem) :
    Runs e a s missing ((e.base+44,absent)::endLog e) (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step absent s := ⟨_,rfl⟩
  have eq : b = (s.setReg .q .rax (addr missing)).setRip (s.rip+7) := by
    rw [hb,absent,step_mov_reg_imm .q .rax _ h.live]; rfl
  have B : At e b 51 e.cpu.mem := by
    rw [eq]
    refine h.same (len := 7) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have one : b.regs.get .rax = addr missing := by rw [eq,Cpu.setRip_regs,setReg_q_same]
  have tail := finish he ha b B missing one
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail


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

private theorem productStep {s b : Cpu} {e : Env} (h : At e s 17 e.cpu.mem)
    (hb : b = step product s) :
    At e b 22 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax *
      s.mem.readSize .q (s.regs.get .rsi + 16) ∧ b.regs.get .rdi = s.regs.get .rdi := by
  rw [hb,product,step_imulr .q .rax _ none (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,rfl⟩
  · intro g hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,Cpu.readMem,Ea.addr,Ea.offset,mulExact]

private theorem stateStep {s : Cpu} (h : s.ms = none) :
    step testState s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + 8)) 0 s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,testState,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset]

private theorem readStep {s : Cpu} (h : s.ms = none) :
    X86.step readKey s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem handleStep {s : Cpu} (h : s.ms = none) :
    X86.step handle s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,handle,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem testKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step testKey s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx)
        (s.mem.readSize .q (s.regs.get .rdi)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]


private def stateResult (m : Memory) (a : Args) :=
  if u64At m (slot m a+8) = 0 then missing else offset m a

private def slotResult (m : Memory) (a : Args) :=
  if u64At m (slot m a) = generation m a then stateResult m a else missing

private theorem inTable {m : Memory} {a : Args}
    (he : Entry m a) (lt : index m a < a.count) : Fits (slot m a) 16 := by
  have := fitAt he lt
  have hf := he.tableFit
  unfold slot
  unfold Fits at hf ⊢
  omega

private theorem below {m : Memory} {a : Args} (he : Entry m a) (lt : index m a < a.count) :
    offset m a < 2^64 := Nat.lt_trans (offsetBound he lt) (by decide)


private def stateLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+37,testState)::(e.base+42,active)::
    (if u64At m (slot m a+8) = 0 then (e.base+44,absent)::endLog e else endLog e)

private def genLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+25,readKey)::(e.base+28,generationShift)::(e.base+32,testKey)::(e.base+35,outdated)::
    (if u64At m (slot m a) = generation m a then stateLog e m a else (e.base+44,absent)::endLog e)

private def entryLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+17,product)::(e.base+22,shiftRow)::genLog e m a

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,handle)::(e.base+3,toHigh)::(e.base+7,toLow)::(e.base+11,countCmp)::(e.base+15,atEnd)::
    (if index m a < a.count then entryLog e m a else (e.base+44,absent)::endLog e)

private def stateData (e : Env) (m : Memory) (a : Args) :=
  DataAccess.mk false (addr (slot m a+8)) 8 :: exitData e a

private def genData (e : Env) (m : Memory) (a : Args) :=
  DataAccess.mk false (addr a.query) 8 :: DataAccess.mk false (addr (slot m a)) 8 ::
    (if u64At m (slot m a) = generation m a then stateData e m a else exitData e a)

private def entryData (e : Env) (m : Memory) (a : Args) :=
  DataAccess.mk false (addr (a.query+16)) 8 :: genData e m a

def accesses (e : Env) (m : Memory) (a : Args) :=
  DataAccess.mk false (addr a.query) 8 :: DataAccess.mk false (addr (a.query+8)) 8 ::
    (if index m a < a.count then entryData e m a else exitData e a)

private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))

private theorem checkState {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (s : Cpu) (h : At e s 37 e.cpu.mem) (ix : s.regs.get .rax = addr (offset m a))
    (row : s.regs.get .rdi = addr (slot m a)) :
    Runs e a s (stateResult m a) (stateLog e m a) (stateData e m a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step testState s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step active b := ⟨_,rfl⟩
  have B : At e b 42 e.cpu.mem := by
    rw [hb,stateStep h.live]
    exact h.same (len := 5) h.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rdi + 8 = addr (slot m a+8) := by
    rw [row]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rdi+8) = addr (u64At m (slot m a+8)) := by
    rw [loc,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (by have := inTable he lt; unfold Fits at this ⊢; omega)
  have flag : Cc.ne.eval b.flags = decide (u64At m (slot m a+8) ≠ 0) := by
    rw [hb,stateStep h.live,val]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    simp only [cc_eq,free,ne_eq,decide_not]
  have fall : b.rip + addr 2 = e.base + addr 44 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 7 = e.base + addr 51 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 7) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨51,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if u64At m (slot m a+8) ≠ 0 then e.base+addr 51 else e.base+addr 44} := by
    rw [ht,active,step_jcc .ne _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if u64At m (slot m a+8) ≠ 0 then 51 else 44) e.cpu.mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  have ixT : t.regs.get .rax = addr (offset m a) := by rw [eq,hb,stateStep h.live]; exact ix
  have obs : accessOf testState s = [⟨false,addr (slot m a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testState,Ea.addr,Ea.offset]
    exact loc
  unfold stateLog stateResult
  by_cases live : u64At m (slot m a+8) = 0
  · simp only [ne_eq,live,not_true_eq_false,ite_false,ite_true] at T ⊢
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (miss he ha t T)
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  · simp only [ite_eq_left live,ite_eq_right live] at T ⊢
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl
      (finish he ha t T _ ixT)
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail


private theorem readGen {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (s b d : Cpu) (hb : b = step readKey s) (hd : d = step generationShift b) (h : At e s 25 e.cpu.mem) (ix : s.regs.get .rax = addr (offset m a))
    (row : s.regs.get .rdi = addr (slot m a)) :
    At e b 28 e.cpu.mem ∧ At e d 32 e.cpu.mem ∧ d.regs.get .rcx = addr (generation m a) ∧
    d.regs.get .rax = addr (offset m a) ∧ d.regs.get .rdi = addr (slot m a) := by
  have B : At e b 28 e.cpu.mem := by
    rw [hb,readStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  have shift := step_shift_reg_nonzero .shr .q .rcx 32#8 (s := b) (len := 4) (show Live b from B.live) (by decide)
  change step generationShift b = _ at shift
  have D : At e d 32 e.cpu.mem := by
    rw [hd,shift]
    refine B.same (len := 4) B.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  have x : b.regs.get .rcx = addr (u64At m a.query) := by
    rw [hb,readStep h.live,Cpu.setRip_regs,setReg_q_same,query ha h,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit; unfold Fits at this ⊢; omega)
  have gen : d.regs.get .rcx = addr (generation m a) := by
    rw [hd,shift]
    simp [show Flags.shiftCount .q 32#8 = 32 from rfl,Value.writeView,trunc_q,getReg_q,Regs.get_set_same,x,high]
  have rowB : b.regs.get .rdi = addr (slot m a) := by rw [hb,readStep h.live]; exact row
  have ixB : b.regs.get .rax = addr (offset m a) := by rw [hb,readStep h.live]; exact ix
  exact ⟨B,D,gen,by rw [hd,shift]; exact ixB,by rw [hd,shift];exact rowB⟩

private theorem genBranch {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (d c t : Cpu) (D : At e d 32 e.cpu.mem) (gen : d.regs.get .rcx = addr (generation m a))
    (ixD : d.regs.get .rax = addr (offset m a)) (rowD : d.regs.get .rdi = addr (slot m a))
    (hc : c = step testKey d) (ht : t = step outdated c) :
    At e c 35 e.cpu.mem ∧ At e t (if u64At m (slot m a) ≠ generation m a then 44 else 37) e.cpu.mem ∧
    t.regs.get .rax = addr (offset m a) ∧ t.regs.get .rdi = addr (slot m a) := by
  have C : At e c 35 e.cpu.mem := by
    rw [hc,testKeyStep D.live]
    exact D.same (len := 3) D.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have y : d.mem.readSize .q (d.regs.get .rdi) = addr (u64At m (slot m a)) := by
    rw [rowD,D.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := inTable he lt; unfold Fits at this ⊢; omega)
  have flag : Cc.ne.eval c.flags = decide (u64At m (slot m a) ≠ generation m a) := by
    rw [hc,testKeyStep D.live,gen,y]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have heq : addr (generation m a) = addr (u64At m (slot m a)) ↔ u64At m (slot m a) = generation m a :=
      eq_comm.trans (sameGen m a)
    simp only [cc_eq,heq,ne_eq,decide_not]
  have fall : c.rip + addr 2 = e.base + addr 37 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 7 = e.base + addr 44 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 7) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨44,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if u64At m (slot m a) ≠ generation m a then e.base+addr 44 else e.base+addr 37} := by
    rw [ht,outdated,step_jcc .ne _ C.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if u64At m (slot m a) ≠ generation m a then 44 else 37) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp

  have ixT : t.regs.get .rax = addr (offset m a) := by rw [eq,hc,testKeyStep D.live]; exact ixD
  have rowT : t.regs.get .rdi = addr (slot m a) := by rw [eq,hc,testKeyStep D.live]; exact rowD
  exact ⟨C,T,ixT,rowT⟩

private theorem genTail {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (t : Cpu) (T : At e t (if u64At m (slot m a) ≠ generation m a then 44 else 37) e.cpu.mem)
    (ixT : t.regs.get .rax = addr (offset m a)) (rowT : t.regs.get .rdi = addr (slot m a)) :
    Runs e a t (slotResult m a)
      (if u64At m (slot m a) = generation m a then stateLog e m a else (e.base+44,absent)::endLog e)
      (if u64At m (slot m a) = generation m a then stateData e m a else exitData e a) := by
    unfold slotResult
    by_cases same : u64At m (slot m a) = generation m a
    · rw [ite_eq_right (fun h => h same)] at T
      simp only [ite_eq_left same]
      exact checkState he ha lt t T ixT rowT
    · simp only [ite_eq_left same,ite_eq_right same] at T ⊢
      exact miss he ha t T

private theorem checkGen {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (s : Cpu) (h : At e s 25 e.cpu.mem) (ix : s.regs.get .rax = addr (offset m a))
    (row : s.regs.get .rdi = addr (slot m a)) :
    Runs e a s (slotResult m a) (genLog e m a) (genData e m a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step readKey s := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step generationShift b := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step testKey d := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step outdated c := ⟨_,rfl⟩
  obtain ⟨B,D,gen,ixD,rowD⟩ := readGen he ha s b d hb hd h ix row
  obtain ⟨C,T,ixT,rowT⟩ := genBranch he ha lt d c t D gen ixD rowD hc ht
  have obs : accessOf readKey s = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readKey,Ea.addr,Ea.offset,query ha h]
  have obs' : accessOf testKey d = [⟨false,addr (slot m a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testKey,Ea.addr,Ea.offset,rowD]
  have tail := genTail he ha lt t T ixT rowT
  have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
  have v := prepend ha D (loaded ha D) rfl (by decide) hc rfl rfl rfl obs' u
  have w := prepend ha B (loaded ha B) rfl (by decide) hd rfl rfl rfl (items := []) rfl v
  have run := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs w
  simp only [List.nil_append,List.cons_append] at run
  unfold genLog genData
  exact run


private theorem selectRow {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (lt : index m a < a.count)
    (s : Cpu) (h : At e s 17 e.cpu.mem) (ix : s.regs.get .rax = addr (index m a))
    (row : s.regs.get .rdi = addr a.table) :
    Runs e a s (slotResult m a) (entryLog e m a) (entryData e m a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step product s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step shiftRow b := ⟨_,rfl⟩
  obtain ⟨B,prod,table⟩ := productStep h hb
  have loc : s.regs.get .rsi + 16 = addr (a.query+16) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have stride : s.mem.readSize .q (s.regs.get .rsi+16) = addr a.stride := by
    rw [loc,h.memory,← he.strideEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit; unfold Fits at this ⊢; omega)
  have off : b.regs.get .rax = addr (offset m a) := by
    rw [prod,ix,stride,← BitVec.ofNat_mul]; rfl
  have add := step_add_reg_op .q .rdi false (.reg .rax) (s := b) (len := 3) (show Live b from B.live) rfl
  change step shiftRow b = _ at add
  have C : At e c 25 e.cpu.mem := by
    rw [hc,add]
    refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
    intro g _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have ptr : c.regs.get .rdi = addr (slot m a) := by
    rw [hc,add]
    simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,off,table,row,slot,BitVec.ofNat_add]
  have obs : accessOf product s = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,product,Ea.addr,Ea.offset]
    exact loc
  have tail := checkGen he ha lt c C (by rw [hc,add];exact off) ptr
  have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl tail
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs v

private theorem checkLimit {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : Cpu) (h : At e s 11 e.cpu.mem)
    (ix : s.regs.get .rax = addr (index m a)) (row : s.regs.get .rdi = addr a.table) :
    Runs e a s (choose m a)
      ((e.base+11,countCmp)::(e.base+15,atEnd)::
        (if index m a < a.count then entryLog e m a else (e.base+44,absent)::endLog e))
      (⟨false,addr (a.query+8),8⟩ :: (if index m a < a.count then entryData e m a else exitData e a)) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
  have B : At e b 15 e.cpu.mem := by
    rw [hb,countCmpStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rsi + 8 = addr (a.query+8) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi+8) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ae.eval b.flags = decide (a.count ≤ index m a) := by
    rw [hb,countCmpStep h.live,ix,val]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound he),Nat.mod_eq_of_lt (indexBound m a),Nat.not_lt,decide_eq_true_eq]
  have fall : b.rip + addr 2 = e.base + addr 17 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 27 = e.base + addr 44 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 27) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨44,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ index m a then e.base+addr 44 else e.base+addr 17} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ index m a then 44 else 17) e.cpu.mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp

  have obs : accessOf countCmp s = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,countCmp,Ea.addr,Ea.offset]
    exact loc
  have tail : Runs e a t (choose m a)
      (if index m a < a.count then entryLog e m a else (e.base+44,absent)::endLog e)
      (if index m a < a.count then entryData e m a else exitData e a) := by
    unfold choose
    by_cases lt : index m a < a.count
    · rw [ite_eq_right (Nat.not_le.mpr lt)] at T
      simp only [ite_eq_left lt]
      exact selectRow he ha lt t T (by rw [eq,hb,countCmpStep h.live]; exact ix)
        (by rw [eq,hb,countCmpStep h.live]; exact row)
    · rw [ite_eq_left (Nat.le_of_not_lt lt)] at T
      simp only [ite_eq_right lt]
      exact miss he ha t T
  have v := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs v


theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step handle e.cpu := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step toHigh b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step toLow c := ⟨_,rfl⟩
  have B : At e b 3 e.cpu.mem := by
    rw [hb,handleStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have left := step_shift_reg_nonzero .shl .q .rax 32#8 (s := b) (len := 4) (show Live b from B.live) (by decide)
  change step toHigh b = _ at left
  have C : At e c 7 e.cpu.mem := by
    rw [hc,left]
    refine B.same (len := 4) B.live rfl rfl ?_ rfl rfl
    intro g hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have right := step_shift_reg_nonzero .shr .q .rax 32#8 (s := c) (len := 4) (show Live c from C.live) (by decide)
  change step toLow c = _ at right
  have D : At e d 11 e.cpu.mem := by
    rw [hd,right]
    refine C.same (len := 4) C.live rfl rfl ?_ rfl rfl
    intro g hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have x : b.regs.get .rax = addr (u64At m a.query) := by
    rw [hb,handleStep h.live,Cpu.setRip_regs,setReg_q_same,query ha h]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit; unfold Fits at this ⊢; omega)
  have y : c.regs.get .rax = addr (u64At m a.query) <<< (32 : Nat) := by
    rw [hc,left]
    simp [show Flags.shiftCount .q 32#8 = 32 from rfl,Value.writeView,trunc_q,getReg_q,Regs.get_set_same,x]
  have ix : d.regs.get .rax = addr (index m a) := by
    rw [hd,right]
    simp [show Flags.shiftCount .q 32#8 = 32 from rfl,Value.writeView,trunc_q,getReg_q,Regs.get_set_same,y,low]
  have row : d.regs.get .rdi = addr a.table := by
    rw [hd,right,hc,left,hb,handleStep h.live]
    exact ha.2.argValues 0 (by simp [argsList])
  have obs : accessOf handle e.cpu = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,handle,Ea.addr,Ea.offset,query ha h]
  have tail := checkLimit he ha d D ix row
  have u := prepend ha C (loaded ha C) rfl (by decide) hd rfl rfl rfl (items := []) rfl tail
  have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  rw [ref_eq]
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs v

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (x : DataAccess) (h : x ∈ accesses e m a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      ∃ j, j+8 ≤ 24 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  rw [accesses,List.mem_cons,List.mem_cons] at h
  rcases h with h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩))
  · split at h
    · next lt =>
      have fit := fitAt he lt
      rw [entryData,genData,List.mem_cons,List.mem_cons,List.mem_cons] at h
      rcases h with h|h|h|h
      · exact Or.inr (Or.inr (Or.inr ⟨16,by decide,h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨offset m a,by omega,h⟩))
      · split at h
        · rcases List.mem_cons.mp h with h|h
          · rw [slot,Nat.add_assoc] at h
            exact Or.inr (Or.inr (Or.inl ⟨offset m a+8,by omega,h⟩))
          · exact (exit h).imp_right Or.inl
        · exact (exit h).imp_right Or.inl
    · exact (exit h).imp_right Or.inl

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


  rcases allowed e m a he x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.count*a.stride))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 24))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem pathSize (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a := by
  unfold trace entryLog genLog stateLog endLog
  split <;> simp only [List.length_cons,List.length_nil,stepBound]
  all_goals first | decide | (split <;> simp only [List.length_cons,List.length_nil])
  all_goals first | decide | (split <;> simp only [List.length_cons,List.length_nil] <;> decide)

theorem equal (kind : Kind) : (spec kind).Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := pathSize e m a
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := refBound he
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


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have q : u64At m₁ a.query = u64At m₂ a.query := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+j) = addr a.query + addr j from BitVec.ofNat_add ..]
    exact Or.inr (within_of_add he.queryFit (by omega : j < 24))
  have idx : index m₁ a = index m₂ a := by rw [index,index,q]
  have gen : generation m₁ a = generation m₂ a := by rw [generation,generation,q]
  have ptr : slot m₁ a = slot m₂ a := by simp only [slot,offset,idx]
  by_cases lt : index m₁ a < a.count
  · have ok := fitAt he lt
    have fields (d : Nat) (hd : d+8 ≤ 16) : u64At m₁ (slot m₁ a+d) = u64At m₂ (slot m₂ a+d) := by
      rw [← ptr]
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      unfold slot
      rw [Nat.add_assoc a.table,Nat.add_assoc a.table,show addr (a.table+(offset m₁ a+d+j)) = addr a.table + addr (offset m₁ a+d+j) from BitVec.ofNat_add ..]
      exact Or.inl (within_of_add he.tableFit (by omega : offset m₁ a+d+j < a.count*a.stride))
    have g : u64At m₁ (slot m₁ a) = u64At m₂ (slot m₂ a) := fields 0 (by decide)
    have st := fields 8 (by decide)
    rw [ptr] at g st
    simp only [trace,accesses,entryLog,genLog,stateLog,entryData,genData,stateData,exitData,endLog,hp.1,hp.2.2.2.2.2.1,and_self,idx,gen,ptr,g,st]
  · simp only [trace,accesses,entryLog,genLog,stateLog,entryData,genData,stateData,exitData,endLog,hp.1,hp.2.2.2.2.2.1,and_self,← idx,ite_eq_right lt]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppConnectionSlot.ControlTrace .api machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 24 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega



end Lantern.X86_64.AppConnectionSlot
