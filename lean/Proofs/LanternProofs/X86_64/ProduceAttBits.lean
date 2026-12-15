import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProduceAttBits
import LanternModels.X86_64.lantern_produce_att_bitsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ProduceAttBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceAttBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1700000
set_option maxRecDepth 8128

private abbrev contract := spec


abbrev imageBytes := lantern_produce_att_bits.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 106*a.count+7



private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdx }), 3⟩
private def atEnd : Instr := ⟨.jcc .ae 46, 2⟩
private def clearFree : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def clearOffset : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
private def readLeft : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, index := some .r10 }), 4⟩
private def cmpRight : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem { base := some .rsi, index := some .r10 }), 4⟩
private def differ : Instr := ⟨.jcc .ne 20, 2⟩
private def offsetInc : Instr := ⟨.bin .add .q (.reg .r10) (.imm 8), 4⟩
private def checkEnd : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩
private def repeatWord : Instr := ⟨.jcc .b (-23), 2⟩
private def collect : Instr := ⟨.bin .add .q (.reg .r8) (.mem { base := some .rdi, disp := 136 }), 7⟩
private def shiftRow : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 504), 7⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-51)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, clearFree, [0x45, 0x31, 0xc0]),
   (5, countCmp, [0x48, 0x3b, 0x02]),
   (8, atEnd, [0x73, 0x2e]),
   (10, clearOffset, [0x45, 0x31, 0xd2]),
   (13, readLeft, [0x4e, 0x8b, 0x0c, 0x17]),
   (17, cmpRight, [0x4e, 0x3b, 0x0c, 0x16]),
   (21, differ, [0x75, 0x14]),
   (23, offsetInc, [0x49, 0x83, 0xc2, 0x08]),
   (27, checkEnd, [0x49, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00]),
   (34, repeatWord, [0x72, 0xe9]),
   (36, collect, [0x4c, 0x03, 0x87, 0x88, 0x00, 0x00, 0x00]),
   (43, shiftRow, [0x48, 0x81, 0xc7, 0xf8, 0x01, 0x00, 0x00]),
   (50, bump, [0x48, 0x83, 0xc0, 0x01]),
   (54, again, [0xeb, 0xcd]),
   (56, publish, [0x4c, 0x89, 0x01]),
   (59, zeroStatus, [0x31, 0xc0]),
   (61, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 62 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 he9 => (regs g hg hc hd he8 he9).trans (h.regs g hg hc hd he8 he9),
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

private theorem flags_sub_b_zf (b : BitVec 8) (f : Flags) :
    (Flags.sub .b (b.setWidth 64) 0x02#64 f).zf = decide (b = 0x02#8) := by
  unfold Flags.sub Flags.fromResult Flags.subResult Value.isZero Value.trunc Size.mask
  dsimp only
  by_cases h : b = 0x02#8
  · subst h; decide
  · have hne : ((b.setWidth 64 - 0x02#64) &&& 255#64) &&& 255#64 ≠ 0#64 := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      have hb : b.toNat < 256 := b.isLt
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at h1
      rw [show (255 % 2 ^ 64 : Nat) = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h1
      rw [show (0x02#8 : BitVec 8).toNat = 2 from rfl]
      omega
    simp [hne, h]

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .r8)).setRip (s.rip + 3) := by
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (fits : i + op.len ≤ 62) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 62)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r10 ∧ g ≠ .rdi ∧ g ≠ .r8 ∧ g ≠ .r9 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2)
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
    (val : s.regs.get .r8 = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rcx = addr a.out :=
    (p.regs .rcx (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+56,publish),(e.base+59,zeroStatus),(e.base+61,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 56 e.cpu.mem)
    (v : Nat) (val : b.regs.get .r8 = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 56 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 61 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rdx)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem bumpStep {s b : Cpu} {e : Env} (h : At e s 50 e.cpu.mem)
    (hb : b = step bump s) :
    At e b 54 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 := by
  have live : Live s := h.live
  rw [hb,bump,step_add_reg_op .q .rax false (.imm 1) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]



private theorem shiftStep {s b : Cpu} {e : Env} (h : At e s 43 e.cpu.mem)
    (hb : b = step shiftRow s) :
    At e b 50 e.cpu.mem ∧ b.regs.get .rdi = s.regs.get .rdi +
      addr 504 ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb,shiftRow,step_add_reg_op .q .rdi false _ live rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset]

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 54 e.cpu.mem) (ht : t = step again s) :
    At e t 5 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-51) = e.base + addr 5 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-51)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨5,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-51) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private def innerPath (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) : Nat → Nat → Log
  | _, 0 => (e.base+36,collect)::tail
  | d, k+1 =>
    (e.base+13,readLeft)::(e.base+17,cmpRight)::(e.base+21,differ)::
      (if u64At m (atIndex a i+d) = u64At m (a.query+d) then
        (e.base+23,offsetInc)::(e.base+27,checkEnd)::(e.base+34,repeatWord)::
          innerPath e m a i tail (d+8) k
      else tail)

private def innerItems (m : Memory) (a : Args) (i : Nat) (tail : List DataAccess) :
    Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (atIndex a i+136),8⟩ :: tail
  | d, k+1 =>
    ⟨false,addr (atIndex a i+d),8⟩ :: ⟨false,addr (a.query+d),8⟩ ::
      (if u64At m (atIndex a i+d) = u64At m (a.query+d) then
        innerItems m a i tail (d+8) k else tail)

private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+5,countCmp)::(e.base+8,atEnd)::endLog e
  | i, n+1 =>
    (e.base+5,countCmp)::(e.base+8,atEnd)::(e.base+10,clearOffset)::
      innerPath e m a i ((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n) 0 16

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr a.size,8⟩ :: exitData e a
  | i, n+1 =>
    ⟨false,addr a.size,8⟩ :: innerItems m a i (items e m a (i+1) n) 0 16

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ counted s, At e s 5 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    s.regs.get .r8 = addr counted → Runs e a s (counted + search m a i n) (path e m a i n) (items e m a i n)

private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))

private theorem advance {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 43 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s (counted + search m a (i+1) n)
      ((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n)
      (items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step shiftRow s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step bump b := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step again c := ⟨_,rfl⟩
  obtain ⟨B,moved,ixB⟩ := shiftStep h hb
  obtain ⟨C,ixC⟩ := bumpStep B hc
  obtain ⟨T,regs⟩ := back ha C ht
  have out : t.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [regs,hc,bump,step_add_reg_op .q .rax false _ (show Live b from B.live) rfl]
    change b.regs.get .rdi = _
    rw [moved,row,show 504 = a.stride from rfl,← BitVec.ofNat_add,nextIndex]
  have index : t.regs.get .rax = addr (i+1) := by
    rw [regs,ixC,ixB,ix]; exact (BitVec.ofNat_add ..).symm
  have keep : t.regs.get .r8 = addr counted := by
    rw [regs,hc,bump,step_add_reg_op .q .rax false _ (show Live b from B.live) rfl]
    change b.regs.get .r8 = _
    rw [hb,shiftRow,step_add_reg_op .q .rdi false _ (show Live s from h.live) rfl]
    exact acc
  have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl (next counted t T index out keep)
  have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl v

private theorem checkCount {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (le : i ≤ a.count) (s b t : Cpu) (h : At e s 5 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (hb : b = step countCmp s) (ht : t = step atEnd b) :
    At e b 8 e.cpu.mem ∧ At e t (if a.count ≤ i then 56 else 10) e.cpu.mem ∧
    t.regs = s.regs ∧ accessOf countCmp s = [⟨false,addr a.size,8⟩] := by
  have B : At e b 8 e.cpu.mem := by
    rw [hb,countCmpStep h.live]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rdx = addr a.size := by
    exact (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  have val : s.mem.readSize .q (s.regs.get .rdx) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      he.sizeFit
  have flag : Cc.ae.eval b.flags = decide (a.count ≤ i) := by
    rw [hb,countCmpStep h.live,ix,val]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    have bound := countBound he
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.not_lt,decide_eq_true_eq]
  have fall : b.rip + addr 2 = e.base + addr 10 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 46 = e.base + addr 56 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 46) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨56,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ i then e.base+addr 56 else e.base+addr 10} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ i then 56 else 10) e.cpu.mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  refine ⟨B,T,?_,?_⟩
  · rw [eq,hb,countCmpStep h.live]; rfl
  · simp [accessOf,dataAccesses,operandAccess,countCmp,Ea.addr,Ea.offset]
    exact loc

private theorem step_clearFree (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step clearFree s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = 0#64 ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step clearFree s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .r8 ^^^ s.getReg .d .r8))
        s.undefBit.1 s.flags)).setReg .d .r8
        (Value.trunc .d (s.getReg .d .r8 ^^^ s.getReg .d .r8))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, clearFree, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .r8 ^^^ s.getReg .d .r8) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .r8 g hg.symm]

private theorem step_clearOffset (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step clearOffset s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r10 = 0#64 ∧
    (∀ g, g ≠ .r10 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step clearOffset s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .r10 ^^^ s.getReg .d .r10))
        s.undefBit.1 s.flags)).setReg .d .r10
        (Value.trunc .d (s.getReg .d .r10 ^^^ s.getReg .d .r10))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, clearOffset, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .r10 ^^^ s.getReg .d .r10) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .r10 g hg.symm]

private theorem addLength {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 36 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s (counted+lengthAt m a i + search m a (i+1) n)
      ((e.base+36,collect)::((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n))
      (⟨false,addr (atIndex a i+136),8⟩ :: items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step collect s := ⟨_,rfl⟩
  have add := step_add_reg_op .q .r8 false (.mem {base := some .rdi, disp := 136})
    (show Live s from h.live) (by decide) (len := 7)
  change step collect s = _ at add
  have B : At e b 43 e.cpu.mem := by
    rw [hb,add]
    refine h.same (len := 7) h.live rfl rfl ?_ ?_ rfl
    · intro g _ _ _ hg _
      cases g <;> first | rfl | exact (hg rfl).elim
    · simp [Flags.add,Flags.fromResult]
  have obs : accessOf collect s = [⟨false,addr (atIndex a i+136),8⟩] := by
    simp [collect,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,row,BitVec.ofNat_add]
  have v : b.regs.get .r8 = addr (counted+lengthAt m a i) := by
    have loc : s.regs.get .rdi + 136 = addr (atIndex a i+136) := by
      rw [row]; exact (BitVec.ofNat_add ..).symm
    have rd : s.mem.readSize .q (s.regs.get .rdi + 136) = addr (lengthAt m a i) := by
      rw [loc,h.memory]
      exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by
        have := fitAt he lt
        have fit := he.tableFit
        unfold Fits at fit ⊢
        unfold atIndex
        omega)
    rw [hb,add]
    simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset,acc,BitVec.ofNat_add]
    exact rd
  have tail := advance he ha i n _ next b B (by rw [hb,add];exact ix) (by rw [hb,add];exact row) v
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

private theorem readStep {s : Cpu} (h : s.ms = none) :
    X86.step readLeft s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r10))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readLeft,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem cmpStep {s : Cpu} (h : s.ms = none) :
    X86.step cmpRight s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9)
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r10)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpRight,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem offsetIncStep {s b : Cpu} {e : Env} (h : At e s 23 e.cpu.mem)
    (hb : b = step offsetInc s) :
    At e b 27 e.cpu.mem ∧ b.regs.get .r10 = s.regs.get .r10 + 8 := by
  have live : Live s := h.live
  rw [hb,offsetInc,step_add_reg_op .q .r10 false (.imm 8) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]


private def Inner (e : Env) (m : Memory) (a : Args) (i n counted d k : Nat) : Prop :=
  ∀ s, At e s (if d < 128 then 13 else 36) e.cpu.mem → s.regs.get .r10 = addr d →
    s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) → s.regs.get .r8 = addr counted →
    Runs e a s ((if same m a i d k then counted+lengthAt m a i else counted) + search m a (i+1) n)
      (innerPath e m a i ((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n) d k)
      (innerItems m a i (items e m a (i+1) n) d k)

private theorem increase {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i n counted d k : Nat) (fits : d+8 ≤ 128) (next : Inner e m a i n counted (d+8) k)
    (s b c t : Cpu) (h : At e s 23 e.cpu.mem) (index : s.regs.get .r10 = addr d)
    (ix0 : s.regs.get .rax = addr i) (row : s.regs.get .rdi = addr (atIndex a i))
    (acc : s.regs.get .r8 = addr counted)
    (hb : b = step offsetInc s) (hc : c = step checkEnd b) (ht : t = step repeatWord c) :
    Runs e a s ((if same m a i (d+8) k then counted+lengthAt m a i else counted) + search m a (i+1) n)
      ((e.base+23,offsetInc)::(e.base+27,checkEnd)::(e.base+34,repeatWord)::
        innerPath e m a i ((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n) (d+8) k)
      (innerItems m a i (items e m a (i+1) n) (d+8) k) := by
  obtain ⟨B,ix⟩ := offsetIncStep h hb
  rw [index,show addr d + 8 = addr (d+8) from (BitVec.ofNat_add ..).symm] at ix
  have cmp := X86.step_cmp_reg_imm (s := b) (len := 7) .q .r10 128 B.live
  change step checkEnd b = _ at cmp
  have C : At e c 34 e.cpu.mem := by
    rw [hc,cmp]
    exact B.same (len := 7) B.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.b.eval c.flags = decide (d+8 < 128) := by
    rw [hc,cmp]
    simp only [getReg_q,trunc_q]
    change Cc.b.eval (Flags.sub .q (b.regs.get .r10) 128 b.flags) = _
    simp only [ccBelow,ix,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d+8 < 2^64)]
    rfl
  have fall : c.rip + addr 2 = e.base + addr 36 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + (-23) = e.base + addr 13 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + (-23)) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨13,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if d+8 < 128 then e.base+addr 13 else e.base+addr 36} := by
    rw [ht,repeatWord,step_jcc .b _ C.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if d+8 < 128 then 13 else 36) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp
  have ix' : t.regs.get .r10 = addr (d+8) := by rw [eq,hc,cmp]; exact ix
  have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl (next t T ix'
    (by rw [eq,hc,cmp,hb,offsetInc,step_add_reg_op .q .r10 false _ (show Live s from h.live) rfl];exact ix0)
    (by rw [eq,hc,cmp,hb,offsetInc,step_add_reg_op .q .r10 false _ (show Live s from h.live) rfl];exact row)
    (by rw [eq,hc,cmp,hb,offsetInc,step_add_reg_op .q .r10 false _ (show Live s from h.live) rfl];exact acc))
  have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl v

private theorem compare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (lt : i < a.count) (d : Nat) (fit : d+8 ≤ 128) (s b c t : Cpu) (h : At e s 13 e.cpu.mem)
    (row : s.regs.get .rdi = addr (atIndex a i)) (index : s.regs.get .r10 = addr d)
    (hb : b = step readLeft s) (hc : c = step cmpRight b) (ht : t = step differ c) :
    At e b 17 e.cpu.mem ∧ At e c 21 e.cpu.mem ∧
    accessOf readLeft s = [⟨false,addr (atIndex a i+d),8⟩] ∧
    accessOf cmpRight b = [⟨false,addr (a.query+d),8⟩] ∧
    t.regs.get .r10 = addr d ∧
    (∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g) ∧
    At e t (if u64At m (atIndex a i+d) = u64At m (a.query+d) then 23 else 43) e.cpu.mem := by
  have B : At e b 17 e.cpu.mem := by
    rw [hb,readStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g _ _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 21 e.cpu.mem := by
    rw [hc,cmpStep B.live]
    exact B.same (len := 4) B.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have ix : b.regs.get .r10 = addr d := by rw [hb,readStep h.live]; exact index
  have pl : s.regs.get .rdi + s.regs.get .r10 = addr (atIndex a i+d) := by
    rw [row,index,← BitVec.ofNat_add]
  have pr : b.regs.get .rsi + b.regs.get .r10 = addr (a.query+d) := by
    rw [query ha B,ix,← BitVec.ofNat_add]
  have x : b.regs.get .r9 = addr (u64At m (atIndex a i+d)) := by
    rw [hb,readStep h.live,Cpu.setRip_regs,setReg_q_same,pl,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (atIndex a i+d) 8 by have := fitAt he lt; have hf := he.tableFit; unfold Fits at hf ⊢; unfold atIndex; omega)
  have y : b.mem.readSize .q (b.regs.get .rsi+b.regs.get .r10) = addr (u64At m (a.query+d)) := by
    rw [pr,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+d) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ne.eval c.flags = !decide (u64At m (atIndex a i+d) = u64At m (a.query+d)) := by
    rw [hc,cmpStep B.live,x,y]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have inj (u v : Nat) (hu : u < 2^64) (hv : v < 2^64) : addr u = addr v ↔ u = v := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv]
    simp only [cc_eq,inj _ _ (SeenSize.u64At_lt _ _) (SeenSize.u64At_lt _ _)]
  have fall : c.rip + addr 2 = e.base + addr 23 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 20 = e.base + addr 43 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 20) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨43,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if u64At m (atIndex a i+d) = u64At m (a.query+d)
        then e.base+addr 23 else e.base+addr 43} := by
    rw [ht,differ,step_jcc .ne _ C.live (fun _ => canon)]
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,ite_not,
      show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  refine ⟨B,C,?_,?_,?_,?_,?_⟩
  · simp [readLeft,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,pl]
  · simp [cmpRight,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,pr]
  · rw [eq,hc,cmpStep B.live]; exact ix
  · intro g ne
    rw [eq,hc,cmpStep B.live,hb,readStep h.live]
    cases g <;> first | rfl | exact (ne rfl).elim
  · rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp


private theorem innerLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (d k : Nat) (fits : d+8*k = 128) : Inner e m a i n counted d k := by
  induction k generalizing d with
  | zero =>
    intro s h _ j row acc
    rw [ite_eq_right (by omega : ¬d < 128)] at h
    exact addLength he ha i n counted lt next s h j row acc
  | succ k ih =>
    intro s h ix j row acc
    rw [ite_eq_left (by omega : d < 128)] at h
    obtain ⟨b,hb⟩ : ∃ b, b = step readLeft s := ⟨_,rfl⟩
    obtain ⟨c,hc⟩ : ∃ c, c = step cmpRight b := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step differ c := ⟨_,rfl⟩
    obtain ⟨B,C,l,r,index,keep,T⟩ := compare he ha i lt d (by omega) s b c t h row ix hb hc ht
    have jt := (keep .rax (by decide)).trans j
    have rt := (keep .rdi (by decide)).trans row
    have ct := (keep .r8 (by decide)).trans acc
    rw [innerPath,innerItems,sameStep]
    by_cases same : u64At m (atIndex a i+d) = u64At m (a.query+d)
    · rw [ite_eq_left same] at T
      rw [ite_eq_left same,ite_eq_left same,decide_eq_true same,Bool.true_and]
      have tail := increase ha i n counted d k (by omega) (ih (d+8) (by omega)) t _ _ _ T index jt rt ct rfl rfl rfl
      have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
      have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl r u
      exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl l v
    · rw [ite_eq_right same] at T
      rw [ite_eq_right same,ite_eq_right same,decide_eq_false same,Bool.false_and]
      have tail := advance he ha i n counted next t T jt rt ct
      have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
      have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl r u
      exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl l v

private theorem inspectRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 10 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s (counted+search m a i (n+1))
      ((e.base+10,clearOffset)::innerPath e m a i ((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n) 0 16)
      (innerItems m a i (items e m a (i+1) n) 0 16) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step clearOffset s := ⟨_,rfl⟩
  obtain ⟨live,mem,pc,df,v,regs⟩ := step_clearOffset s h.live
  have B : At e b 13 e.cpu.mem := by
    rw [hb]
    refine h.same (len := 3) live pc mem (fun g _ hg _ _ _ => regs g hg) df ?_
    have stopped : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,clearOffset,stopped,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,floatingState,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit]
  have rest := innerLoop he ha i n counted lt next 0 16 (by decide) b
    (by rw [ite_eq_left (by decide : 0 < 128)];exact B) (by rw [hb];exact v)
    (by rw [hb];exact (regs _ (by decide)).trans ix)
    (by rw [hb];exact (regs _ (by decide)).trans row)
    (by rw [hb];exact (regs _ (by decide)).trans acc)
  rw [more]
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro counted s h ix row acc
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_left (by omega : a.count ≤ i)] at T
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (finish he ha t T counted (by rw [regs,acc]))
    rw [empty,Nat.add_zero]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  | succ n ih =>
    intro counted s h ix row acc
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at T
    have rest := inspectRow he ha i n counted (by omega) (ih (i+1) (by omega)) t T (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,acc])
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
    rw [path,items]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,zeroStatus) :: (e.base+2,clearFree) :: path e m a 0 a.count

def accesses (e : Env) (m : Memory) (a : Args) := items e m a 0 a.count

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus e.cpu := ⟨_,rfl⟩
  obtain ⟨B,zero⟩ := zeroed h hb
  have row : b.regs.get .rdi = addr (atIndex a 0) := by
    obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 e.cpu h.live
    rw [hb,show (step zeroStatus e.cpu).regs.get .rdi = e.cpu.regs.get .rdi from regs .rdi (by decide)]
    simp only [atIndex,Nat.zero_mul,Nat.add_zero]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨c,hc⟩ : ∃ c, c = step clearFree b := ⟨_,rfl⟩
  obtain ⟨live,mem,pc,df,v,regs⟩ := step_clearFree b B.live
  have C : At e c 5 e.cpu.mem := by
    rw [hc]
    refine B.same (len := 3) live pc mem (fun g _ _ _ hg _ => regs g hg) df ?_
    have stopped : b.stopped = false := by simp [Cpu.stopped,B.live]
    simp [X86.step,clearFree,stopped,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,floatingState,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit]
  have tail := loop he ha a.count 0 (Nat.zero_add _) 0 c C
    (by rw [hc];exact (regs .rax (by decide)).trans zero)
    (by rw [hc];exact (regs .rdi (by decide)).trans row)
    (by rw [hc];exact v)
  have rest := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl tail
  rw [ref_eq,← Nat.zero_add (search m a 0 a.count)]
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (k d : Nat) (fit : d+k ≤ a.count) (x : DataAccess) (h : x ∈ items e m a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j w, j+w ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+j),w⟩) ∨
      (∃ j, j+8 ≤ 8 ∧ x = ⟨false,addr (a.size+j),8⟩) ∨
      ∃ j, j+8 ≤ 128 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  induction k generalizing d with
  | zero =>
    rw [items,List.mem_cons] at h
    rcases h with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,h⟩)))
    · exact (exit h).imp_right Or.inl
  | succ k ih =>
    rw [items,List.mem_cons] at h
    rcases h with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,h⟩)))
    · have bound := fitAt he (i := d) (by omega)
      suffices loop : ∀ n j, j+8*n = 128 →
          x ∈ innerItems m a d (items e m a (d+1) k) j n →
          x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
          (∃ u w, u+w ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+u),w⟩) ∨
          (∃ u, u+8 ≤ 8 ∧ x = ⟨false,addr (a.size+u),8⟩) ∨
          ∃ u, u+8 ≤ 128 ∧ x = ⟨false,addr (a.query+u),8⟩ from loop 16 0 rfl h
      clear h
      intro n
      induction n with
      | zero =>
        intro j _ mem
        rw [innerItems,List.mem_cons] at mem
        rcases mem with mem|mem
        · exact Or.inr (Or.inr (Or.inl ⟨d*a.stride+136,8,bound,
            by simpa [atIndex,Nat.add_assoc] using mem⟩))
        · exact ih (d+1) (by omega) mem
      | succ n recStep =>
        intro j size mem
        rw [innerItems,List.mem_cons,List.mem_cons] at mem
        rcases mem with mem|mem|mem
        · exact Or.inr (Or.inr (Or.inl ⟨d*a.stride+j,8,by omega,
            by simpa [atIndex,Nat.add_assoc] using mem⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,by omega,mem⟩)))
        · split at mem
          · exact recStep (j+8) (by omega) mem
          · exact ih (d+1) (by omega) mem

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


  rcases allowed e m a he a.count 0 (by omega) x hraw with rfl | rfl | ⟨d,w,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < w := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.count*a.stride))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.sizeFit (by omega : d+j < 8)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 128)))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem innerSize (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) (k d : Nat) :
    (innerPath e m a i tail d k).length ≤ tail.length+1+6*k := by
  induction k generalizing d with
  | zero => simp [innerPath]
  | succ k ih =>
    have := ih (d+8)
    rw [innerPath]
    split <;> simp only [List.length_cons] <;> omega

private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 106*n+5 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    have h := ih (i+1)
    have g := innerSize e m a i ((e.base+43,shiftRow)::(e.base+50,bump)::(e.base+54,again)::path e m a (i+1) n) 16 0
    rw [path]
    simp only [List.length_cons] at g ⊢
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (Nat.succ_le_succ (pathSize e m a a.count 0))
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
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


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have innerEq (i : Nat) (lt : i < a.count) (tail : Log) (ts : List DataAccess)
      (k d : Nat) (fits : d+8*k = 128) :
      innerPath e₁ m₁ a i tail d k = innerPath e₂ m₂ a i tail d k ∧
      innerItems m₁ a i ts d k = innerItems m₂ a i ts d k := by
    induction k generalizing d with
    | zero => simp [innerPath,innerItems,hp.1]
    | succ k ih =>
      obtain ⟨l,r⟩ := rowAgree he (fun q h => hm q h fun t => t) i lt d (by omega)
      obtain ⟨p,u⟩ := ih (d+8) (by omega)
      simp only [innerPath,innerItems,hp.1,l,r,p,u,and_self]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      simp only [path,items,hp.1,same.1,same.2]
      obtain ⟨p,u⟩ := innerEq d (by omega)
        ((e₂.base+43,shiftRow)::(e₂.base+50,bump)::(e₂.base+54,again)::path e₂ m₂ a (d+1) k)
        (items e₂ m₂ a (d+1) k) 16 0 (by decide)
      simp only [p,u,and_self]
  have all := aux a.count 0 (by omega)
  exact ⟨by simp only [trace,hp.1,all.1],all.2⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.ProduceAttBits.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x23000, 0x30000, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.size)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (intro i lt; change i < 0 at lt; omega) | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 128 p ∨ Within 0x23000 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.ProduceAttBits
