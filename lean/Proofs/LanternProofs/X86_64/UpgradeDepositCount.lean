import LanternReference.GetMaxPayloadGasLimit
import LanternReference.UpgradeDepositCount
import LanternModels.X86_64.lantern_upgrade_deposit_countImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.UpgradeDepositCount

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeDepositCount Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1700000
set_option maxRecDepth 8128

private abbrev contract := spec


abbrev imageBytes := lantern_upgrade_deposit_count.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 13*a.count+8



private def threshold : Instr := ⟨.mov .q (.reg .r9) (.imm 32000000000), 10⟩
private def testEpoch : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 104 }) (.imm (-1)), 5⟩
private def pending : Instr := ⟨.jcc .e 11, 2⟩
private def testBalance : Instr := ⟨.bin .cmp .q (.reg .r9) (.mem { base := some .rdx }), 3⟩
private def noExcess : Instr := ⟨.jcc .ae 4, 2⟩
private def shiftBal : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩
private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def atEnd : Instr := ⟨.jcc .ae 39, 2⟩
private def testKey : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi, disp := 48 }) (.imm 0x02), 4⟩
private def skipBusy : Instr := ⟨.jcc .ne 9, 2⟩
private def incCount : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩
private def clearFree : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def shiftRow : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 128), 7⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-45)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, clearFree, [0x45, 0x31, 0xc0]),
   (5, threshold, [0x49, 0xb9, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00]),
   (15, countCmp, [0x48, 0x3b, 0x46, 0x08]),
   (19, atEnd, [0x73, 0x27]),
   (21, testEpoch, [0x48, 0x83, 0x7f, 0x68, 0xff]),
   (26, pending, [0x74, 0x0b]),
   (28, testKey, [0x80, 0x7f, 0x30, 0x02]),
   (32, skipBusy, [0x75, 0x09]),
   (34, testBalance, [0x4c, 0x3b, 0x0a]),
   (37, noExcess, [0x73, 0x04]),
   (39, incCount, [0x49, 0x83, 0xc0, 0x01]),
   (43, shiftRow, [0x48, 0x81, 0xc7, 0x80, 0x00, 0x00, 0x00]),
   (50, shiftBal, [0x48, 0x83, 0xc2, 0x08]),
   (54, bump, [0x48, 0x83, 0xc0, 0x01]),
   (58, again, [0xeb, 0xd3]),
   (60, publish, [0x4c, 0x89, 0x01]),
   (63, zeroStatus, [0x31, 0xc0]),
   (65, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 66 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → t.regs.get g = s.regs.get g)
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
    (fits : i + op.len ≤ 66) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 66)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rdx ∧ g ≠ .rdi ∧ g ≠ .r8 ∧ g ≠ .r9 := by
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
  [(e.base+60,publish),(e.base+63,zeroStatus),(e.base+65,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 60 e.cpu.mem)
    (v : Nat) (val : b.regs.get .r8 = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 60 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 65 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem testKeyStep {s : Cpu} (hlive : s.ms = none) :
    X86.step testKey s =
      (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi + 48)) 0x02#64 s.flags)).setRip
        (s.rip + 4#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .b 0x02#64 = 0x02#64 := by decide
  simp [X86.step, hstop, testKey, Op.lockIllegal, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, htr]

private theorem testEpochStep {s : Cpu} (h : s.ms = none) :
    X86.step testEpoch s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + 104))
        (-1) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testEpoch,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset]

private theorem testBalanceStep {s : Cpu} (h : s.ms = none) :
    X86.step testBalance s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9)
        (s.mem.readSize .q (s.regs.get .rdx)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testBalance,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset]

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem bumpStep {s b : Cpu} {e : Env} (h : At e s 54 e.cpu.mem)
    (hb : b = step bump s) :
    At e b 58 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 := by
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
      addr 128 ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb,shiftRow,step_add_reg_op .q .rdi false _ live rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset]

private theorem balStep {s b : Cpu} {e : Env} (h : At e s 50 e.cpu.mem)
    (hb : b = step shiftBal s) :
    At e b 54 e.cpu.mem ∧ b.regs.get .rdx = s.regs.get .rdx +
      addr 8 ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb,shiftBal,step_add_reg_op .q .rdx false _ live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult,Cpu.readMem,Ea.addr,Ea.offset]

private theorem incCountStep {s b : Cpu} {e : Env} (h : At e s 39 e.cpu.mem)
    (hb : b = step incCount s) :
    At e b 43 e.cpu.mem ∧ b.regs.get .r8 = s.regs.get .r8 + 1 := by
  have live : Live s := h.live
  rw [hb,incCount,step_add_reg_op .q .r8 false (.imm 1) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]



private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 58 e.cpu.mem) (ht : t = step again s) :
    At e t 15 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-45) = e.base + addr 15 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-45)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨15,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-45) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+15,countCmp)::(e.base+19,atEnd)::endLog e
  | i, n+1 =>
    (e.base+15,countCmp)::(e.base+19,atEnd)::(e.base+21,testEpoch)::(e.base+26,pending)::
      (if waiting m a i then (e.base+39,incCount)::(e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n else (e.base+28,testKey)::(e.base+32,skipBusy)::
      (if compounding m a i then (e.base+34,testBalance)::(e.base+37,noExcess)::((if excess m a i then [(e.base+39,incCount)] else []) ++
        (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n) else (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n))

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr (a.query+8),8⟩ :: exitData e a
  | i, n+1 =>
    ⟨false,addr (a.query+8),8⟩ :: ⟨false,addr (activation a i),8⟩ :: (if waiting m a i then items e m a (i+1) n else ⟨false,addr (credential a i),1⟩ :: (if compounding m a i then ⟨false,addr (balance a i),8⟩ :: items e m a (i+1) n else items e m a (i+1) n))

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ counted s, At e s 15 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex a i) →
    s.regs.get .rdx = addr (balance a i) → s.regs.get .r9 = 32000000000 →
    s.regs.get .r8 = addr counted → Runs e a s (counted + search m a i n) (path e m a i n) (items e m a i n)

private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))

private theorem advance {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 43 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (bal : s.regs.get .rdx = addr (balance a i))
    (minBal : s.regs.get .r9 = 32000000000) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s (counted + search m a (i+1) n)
      ((e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n)
      (items e m a (i+1) n) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step shiftRow s := ⟨_,rfl⟩
  obtain ⟨q,hq⟩ : ∃ q, q = step shiftBal b := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step bump q := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step again c := ⟨_,rfl⟩
  obtain ⟨B,moved,ixB⟩ := shiftStep h hb
  obtain ⟨Q,added,ixQ⟩ := balStep B hq
  obtain ⟨C,ixC⟩ := bumpStep Q hc
  obtain ⟨T,regs⟩ := back ha C ht
  have out : t.regs.get .rdi = addr (atIndex a (i+1)) := by
    rw [regs,hc,bump,step_add_reg_op .q .rax false _ (show Live q from Q.live) rfl]
    change q.regs.get .rdi = _
    rw [hq,shiftBal,step_add_reg_op .q .rdx false _ (show Live b from B.live) rfl]
    change b.regs.get .rdi = _
    rw [moved,row,show 128 = a.stride from rfl,← BitVec.ofNat_add,nextIndex]
  have index : t.regs.get .rax = addr (i+1) := by
    rw [regs,ixC,ixQ,ixB,ix]; exact (BitVec.ofNat_add ..).symm
  have bp : t.regs.get .rdx = addr (balance a (i+1)) := by
    rw [regs,hc,bump,step_add_reg_op .q .rax false _ (show Live q from Q.live) rfl]
    change q.regs.get .rdx = _
    rw [added,hb,shiftRow,step_add_reg_op .q .rdi false _ (show Live s from h.live) rfl]
    change s.regs.get .rdx + addr 8 = _
    rw [bal,← BitVec.ofNat_add,nextBalance]
  have keep : t.regs.get .r8 = addr counted ∧ t.regs.get .r9 = 32000000000 := by
    rw [regs,hc,bump,step_add_reg_op .q .rax false _ (show Live q from Q.live) rfl]
    change q.regs.get .r8 = _ ∧ q.regs.get .r9 = _
    rw [hq,shiftBal,step_add_reg_op .q .rdx false _ (show Live b from B.live) rfl]
    change b.regs.get .r8 = _ ∧ b.regs.get .r9 = _
    rw [hb,shiftRow,step_add_reg_op .q .rdi false _ (show Live s from h.live) rfl]
    exact ⟨acc,minBal⟩
  have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl (next counted t T index out bp keep.2 keep.1)
  have v := prepend ha Q (loaded ha Q) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  have w := prepend ha B (loaded ha B) rfl (by decide) hq rfl rfl rfl (items := []) rfl v
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl w

private theorem checkCount {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (le : i ≤ a.count) (s b t : Cpu) (h : At e s 15 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (hb : b = step countCmp s) (ht : t = step atEnd b) :
    At e b 19 e.cpu.mem ∧ At e t (if a.count ≤ i then 60 else 21) e.cpu.mem ∧
    t.regs = s.regs ∧ accessOf countCmp s = [⟨false,addr (a.query+8),8⟩] := by
  have B : At e b 19 e.cpu.mem := by
    rw [hb,countCmpStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rsi + 8 = addr (a.query+8) := by
    rw [query ha h]; exact (BitVec.ofNat_add ..).symm
  have val : s.mem.readSize .q (s.regs.get .rsi+8) = addr a.count := by
    rw [loc,h.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+8) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ae.eval b.flags = decide (a.count ≤ i) := by
    rw [hb,countCmpStep h.live,ix,val]
    change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
    have bound := countBound he
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.not_lt,decide_eq_true_eq]
  have fall : b.rip + addr 2 = e.base + addr 21 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 39 = e.base + addr 60 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 39) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨60,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if a.count ≤ i then e.base+addr 60 else e.base+addr 21} := by
    rw [ht,atEnd,step_jcc .ae _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if a.count ≤ i then 60 else 21) e.cpu.mem := by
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

private theorem increment {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (_lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 39 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (bal : s.regs.get .rdx = addr (balance a i))
    (minBal : s.regs.get .r9 = 32000000000) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s ((counted+1) + search m a (i+1) n)
      ((e.base+39,incCount)::(e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n)
      (items e m a (i+1) n) := by
  obtain ⟨d,hd⟩ : ∃ d, d = step incCount s := ⟨_,rfl⟩
  obtain ⟨D,val⟩ := incCountStep h hd
  rw [acc,show addr counted + 1 = addr (counted+1) from (BitVec.ofNat_add ..).symm] at val
  have rest := advance he ha i n (counted+1) next d D
    (by rw [hd,incCount,step_add_reg_op .q .r8 false (.imm 1) (show Live s from h.live) rfl];exact ix)
    (by rw [hd,incCount,step_add_reg_op .q .r8 false (.imm 1) (show Live s from h.live) rfl];exact row)
    (by rw [hd,incCount,step_add_reg_op .q .r8 false (.imm 1) (show Live s from h.live) rfl];exact bal)
    (by rw [hd,incCount,step_add_reg_op .q .r8 false (.imm 1) (show Live s from h.live) rfl];exact minBal)
    val
  exact prepend ha h (loaded ha h) rfl (by decide) hd rfl rfl rfl (items := []) rfl rest

private theorem excessCase {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 34 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (bal : s.regs.get .rdx = addr (balance a i))
    (minBal : s.regs.get .r9 = 32000000000) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s ((if excess m a i then counted+1 else counted) + search m a (i+1) n)
      ((e.base+34,testBalance)::(e.base+37,noExcess)::((if excess m a i then [(e.base+39,incCount)] else []) ++
        (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n))
      (⟨false,addr (balance a i),8⟩ :: items e m a (i+1) n) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step testBalance s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step noExcess c := ⟨_,rfl⟩
  have C : At e c 37 e.cpu.mem := by
    rw [hc,testBalanceStep h.live]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have fit : Fits (balance a i) 8 := by
    have hf := he.balancesFit
    unfold Fits at hf ⊢
    unfold balance
    omega
  have flag : Cc.b.eval c.flags = decide (excess m a i) := by
    rw [hc,testBalanceStep h.live,minBal,bal,h.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit,
      Cpu.setRip_flags,Cpu.setFlags_flags,ccBelow]
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.lt_def,decide_eq_true_eq,word,excess]
    rfl
  have fall : c.rip + addr 2 = e.base + addr 39 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 4 = e.base + addr 43 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 4) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨43,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if excess m a i then e.base+addr 39 else e.base+addr 43} := by
    rw [ht,noExcess,step_jcc .ae _ C.live (fun _ => canon)]
    rw [show Cc.ae.eval c.flags = !Cc.b.eval c.flags from rfl]
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if excess m a i then 39 else 43) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp
  have regs : t.regs = s.regs := by rw [eq,hc,testBalanceStep h.live]; rfl
  have obs : accessOf testBalance s = [⟨false,addr (balance a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testBalance,Ea.addr,Ea.offset,bal]
  by_cases take : excess m a i
  · simp only [ite_eq_left take,List.cons_append,List.nil_append] at T ⊢
    have z := increment he ha i n counted lt next t T
      (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl z
    exact prepend ha h (loaded ha h) rfl (by decide) hc rfl rfl rfl obs u
  · simp only [ite_eq_right take,List.cons_append,List.nil_append] at T ⊢
    have z := advance he ha i n counted next t T
      (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl z
    exact prepend ha h (loaded ha h) rfl (by decide) hc rfl rfl rfl obs u

private theorem prefixCase {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 28 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (bal : s.regs.get .rdx = addr (balance a i))
    (minBal : s.regs.get .r9 = 32000000000) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s ((if compounding m a i ∧ excess m a i then counted+1 else counted) + search m a (i+1) n)
      ((e.base+28,testKey)::(e.base+32,skipBusy)::
      (if compounding m a i then (e.base+34,testBalance)::(e.base+37,noExcess)::((if excess m a i then [(e.base+39,incCount)] else []) ++
        (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n) else (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n))
      (⟨false,addr (credential a i),1⟩ :: (if compounding m a i then ⟨false,addr (balance a i),8⟩ :: items e m a (i+1) n else items e m a (i+1) n)) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step testKey s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step skipBusy c := ⟨_,rfl⟩
  have C : At e c 32 e.cpu.mem := by
    rw [hc,testKeyStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rdi + 48 = addr (credential a i) := by
    rw [row];exact (BitVec.ofNat_add ..).symm
  have flag : Cc.e.eval c.flags = decide (compounding m a i) := by
    rw [hc,testKeyStep h.live,loc]
    have hread : s.mem.readSize .b (addr (credential a i)) = (m (addr (credential a i))).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,h.memory,ha.2.memory]
    rw [hread,Cpu.setRip_flags,Cpu.setFlags_flags]
    exact flags_sub_b_zf _ _
  have fall : c.rip + addr 2 = e.base + addr 34 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 9 = e.base + addr 43 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 9) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨43,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if compounding m a i then e.base+addr 34 else e.base+addr 43} := by
    rw [ht,skipBusy,step_jcc .ne _ C.live (fun _ => canon)]
    rw [show Cc.ne.eval c.flags = !Cc.e.eval c.flags from rfl]
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if compounding m a i then 34 else 43) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp
  have regs : t.regs = s.regs := by rw [eq,hc,testKeyStep h.live]; rfl
  have obs : accessOf testKey s = [⟨false,addr (credential a i),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testKey,Ea.addr,Ea.offset]
    exact loc
  by_cases take : compounding m a i
  · simp only [ite_eq_left take,List.cons_append,List.nil_append] at T ⊢
    have z := excessCase he ha i n counted lt next t T
      (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl z
    simp [hit,take] at u ⊢
    exact prepend ha h (loaded ha h) rfl (by decide) hc rfl rfl rfl obs u
  · simp only [ite_eq_right take,List.cons_append,List.nil_append] at T ⊢
    have z := advance he ha i n counted next t T
      (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl z
    simp [hit,take] at u ⊢
    exact prepend ha h (loaded ha h) rfl (by decide) hc rfl rfl rfl obs u

private theorem compare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n counted : Nat) (lt : i < a.count) (next : Chain e m a (i+1) n)
    (s : Cpu) (h : At e s 21 e.cpu.mem) (ix : s.regs.get .rax = addr i)
    (row : s.regs.get .rdi = addr (atIndex a i)) (bal : s.regs.get .rdx = addr (balance a i))
    (minBal : s.regs.get .r9 = 32000000000) (acc : s.regs.get .r8 = addr counted) :
    Runs e a s (counted + search m a i (n+1))
      ((e.base+21,testEpoch)::(e.base+26,pending)::
      (if waiting m a i then (e.base+39,incCount)::(e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n else (e.base+28,testKey)::(e.base+32,skipBusy)::
      (if compounding m a i then (e.base+34,testBalance)::(e.base+37,noExcess)::((if excess m a i then [(e.base+39,incCount)] else []) ++
        (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n) else (e.base+43,shiftRow)::(e.base+50,shiftBal)::(e.base+54,bump)::(e.base+58,again)::path e m a (i+1) n)))
      (⟨false,addr (activation a i),8⟩ :: (if waiting m a i then items e m a (i+1) n else ⟨false,addr (credential a i),1⟩ :: (if compounding m a i then ⟨false,addr (balance a i),8⟩ :: items e m a (i+1) n else items e m a (i+1) n))) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step testEpoch s := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step pending c := ⟨_,rfl⟩
  have C : At e c 26 e.cpu.mem := by
    rw [hc,testEpochStep h.live]
    exact h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have loc : s.regs.get .rdi + 104 = addr (activation a i) := by
    rw [row]; exact (BitVec.ofNat_add ..).symm
  have fit : Fits (activation a i) 8 := by
    have hf := he.tableFit
    have := fitEpoch he lt
    unfold Fits at hf ⊢
    unfold activation atIndex
    omega
  have flag : Cc.e.eval c.flags = decide (waiting m a i) := by
    rw [hc,testEpochStep h.live,loc,h.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit,
      Cpu.setRip_flags,Cpu.setFlags_flags]
    have zf (x : Val) (f : Flags) : Cc.e.eval (Flags.sub .q x (-1) f) = decide (x = -1) := by
      apply Bool.eq_iff_iff.mpr
      simp [Flags.sub,Flags.fromResult,Cc.eval,Flags.subResult,Value.trunc,Value.isZero,Size.mask]
      rw [show 18446744073709551615#64 = BitVec.allOnes 64 by decide,
        BitVec.and_allOnes,BitVec.and_allOnes]
      bv_omega
    rw [zf]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← BitVec.toNat_inj,word,waiting]
    rfl
  have fall : c.rip + addr 2 = e.base + addr 28 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 11 = e.base + addr 39 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 11) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨39,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if waiting m a i then e.base+addr 39 else e.base+addr 28} := by
    rw [ht,pending,step_jcc .e _ C.live (fun _ => canon)]
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,ite_not,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if waiting m a i then 39 else 28) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp
  have regs : t.regs = s.regs := by rw [eq,hc,testEpochStep h.live]; rfl
  have obs : accessOf testEpoch s = [⟨false,addr (activation a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,testEpoch,Ea.addr,Ea.offset]
    exact loc
  rw [more]
  by_cases take : waiting m a i
  · simp only [ite_eq_left take,List.cons_append,List.nil_append] at T ⊢
    have z := increment he ha i n counted lt next t T
      (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl z
    simp [hit,take] at u ⊢
    exact prepend ha h (loaded ha h) rfl (by decide) hc rfl rfl rfl obs u
  · simp only [ite_eq_right take,List.cons_append,List.nil_append] at T ⊢
    have z := prefixCase he ha i n counted lt next t T
      (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl z
    simp [hit,take] at u ⊢
    exact prepend ha h (loaded ha h) rfl (by decide) hc rfl rfl rfl obs u

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (total : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro counted s h ix row bal minBal acc
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_left (by omega : a.count ≤ i)] at T
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl (finish he ha t T counted (by rw [regs,acc]))
    rw [empty,Nat.add_zero]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail
  | succ n ih =>
    intro counted s h ix row bal minBal acc
    obtain ⟨b,hb⟩ : ∃ b, b = step countCmp s := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,T,regs,obs⟩ := checkCount he ha i (by omega) s b t h ix hb ht
    rw [ite_eq_right (by omega : ¬a.count ≤ i)] at T
    have rest := compare he ha i n counted (by omega) (ih (i+1) (by omega)) t T (by rw [regs,ix]) (by rw [regs,row]) (by rw [regs,bal]) (by rw [regs,minBal]) (by rw [regs,acc])
    have tail := prepend ha B (loaded ha B) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest
    rw [path,items]
    exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl obs tail

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,zeroStatus) :: (e.base+2,clearFree) :: (e.base+5,threshold) :: path e m a 0 a.count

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
  obtain ⟨q,hq⟩ : ∃ q, q = step threshold c := ⟨_,rfl⟩
  have eq : q = (c.setReg .q .r9 32000000000).setRip (c.rip + 10) := by
    have ns : c.stopped = false := by simp [Cpu.stopped,C.live]
    rw [hq]
    simp [X86.step,threshold,ns,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand]
  have Q : At e q 15 e.cpu.mem := by
    rw [eq]
    refine C.same (len := 10) C.live rfl rfl ?_ rfl rfl
    intro g _ _ _ _ ne
    cases g <;> first | rfl | exact (ne rfl).elim
  have bp : b.regs.get .rdx = addr (balance a 0) := by
    obtain ⟨_,_,_,_,_,gr⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 e.cpu h.live
    rw [hb,show (step zeroStatus e.cpu).regs.get .rdx = e.cpu.regs.get .rdx from gr .rdx (by decide)]
    simp only [balance,Nat.zero_mul,Nat.add_zero]
    exact ha.2.argValues 2 (by simp [argsList])
  have tail := loop he ha a.count 0 (Nat.zero_add _) 0 q Q
    (by rw [eq];change c.regs.get .rax = _;rw [hc];exact (regs .rax (by decide)).trans zero)
    (by rw [eq];change c.regs.get .rdi = _;rw [hc];exact (regs .rdi (by decide)).trans row)
    (by rw [eq];change c.regs.get .rdx = _;rw [hc];exact (regs .rdx (by decide)).trans bp)
    (by rw [eq];rfl)
    (by rw [eq];change c.regs.get .r8 = _;rw [hc];exact v)
  have init := prepend ha C (loaded ha C) rfl (by decide) hq rfl rfl rfl (items := []) rfl tail
  have rest := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl init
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
      (∃ j, j+8 ≤ a.count*8 ∧ x = ⟨false,addr (a.balances+j),8⟩) ∨
      ∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  induction k generalizing d with
  | zero =>
    rw [items,List.mem_cons] at h
    rcases h with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩)))
    · exact (exit h).imp_right Or.inl
  | succ k ih =>
    rw [items,List.mem_cons,List.mem_cons] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨d*a.stride+104,8,fitEpoch he (by omega),
        by simpa [activation,atIndex,Nat.add_assoc] using h⟩))
    · split at h
      · exact ih (d+1) (by omega) h
      rw [List.mem_cons] at h
      rcases h with h|h
      · exact Or.inr (Or.inr (Or.inl ⟨d*a.stride+48,1,by have := fitAt he (by omega : d < a.count);omega,
          by simpa [credential,atIndex,Nat.add_assoc] using h⟩))
      split at h
      · rw [List.mem_cons] at h
        rcases h with h|h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d*8,by omega,h⟩)))
        · exact ih (d+1) (by omega) h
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
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.balancesFit (by omega : d+j < a.count*8)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 16)))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 13*n+5 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    have := ih (i+1)
    rw [path]
    repeat' first | split | (simp only [List.cons_append,List.nil_append,List.length_cons]; omega)

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (pathSize e m a a.count 0)))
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


  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      obtain ⟨w,p,b,_⟩ := rowAgree he (fun q h => hm q h fun t => t) d (by omega)
      simp only [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1,w,p,b,same.1,same.2,and_self]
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

abbrev ControlTrace : Prop := Lantern.Reference.UpgradeDepositCount.ControlTrace machine controlExecution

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
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.balances)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 16 p ∨ Within 0x23000 0 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.UpgradeDepositCount
