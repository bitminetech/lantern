import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProduceSameData
import LanternModels.X86_64.lantern_produce_same_dataImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_produce_same_data

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSameData Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev imageBytes := lantern_produce_same_data.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 101


private def start : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
private def readLeft : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, index := some .rcx }), 4⟩
private def cmpRight : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, index := some .rcx }), 4⟩
private def differ : Instr := ⟨.jcc .ne 24, 2⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩
private def checkEnd : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩
private def again : Instr := ⟨.jcc .b (-23), 2⟩
private def yes : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, start, [0x31, 0xc9]),
   (2, readLeft, [0x48, 0x8b, 0x04, 0x0f]),
   (6, cmpRight, [0x48, 0x3b, 0x04, 0x0e]),
   (10, differ, [0x75, 0x18]),
   (12, bump, [0x48, 0x83, 0xc1, 0x08]),
   (16, checkEnd, [0x48, 0x81, 0xf9, 0x80, 0x00, 0x00, 0x00]),
   (23, again, [0x72, 0xe9]),
   (25, yes, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (30, publish, [0x48, 0x89, 0x02]),
   (33, zeroStatus, [0x31, 0xc0]),
   (35, returnInstr, [0xc3]),
   (36, zeroStatus, [0x31, 0xc0]),
   (38, publish, [0x48, 0x89, 0x02]),
   (41, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 42 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc => (regs g hg hc).trans (h.regs g hg hc),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide)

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
    (fits : i + op.len ≤ 42) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 42)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2)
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
    (p.regs .rdx (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList,ConsensusEquality.argsList]))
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private def bad (e : Env) : Log :=
  [(e.base+addr 36,zeroStatus),(e.base+addr 38,publish),(e.base+addr 41,returnInstr)]

private def good (e : Env) : Log :=
  [(e.base+addr 25,yes),(e.base+addr 30,publish),(e.base+addr 33,zeroStatus),
    (e.base+addr 35,returnInstr)]

private theorem mismatch {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 36 e.cpu.mem) :
    Runs e a s 0 (bad e) (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨B,v⟩ := zeroed h hb
  obtain ⟨C,w⟩ := setFlag ha 38 0 b c B hc v
  have last := done he ha 0 41 rfl (by decide) c C (by rw [hc,storeStep B.live]; exact v)
  have tail := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w last
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private theorem matched {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 25 e.cpu.mem) :
    Runs e a s 1 (good e) (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step yes s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  have eq : b = (s.setReg .q .rax 1).setRip (s.rip+5) := by
    rw [hb,yes,step_mov_reg_imm .d .rax _ h.live]; rfl
  have B : At e b 30 e.cpu.mem := by
    rw [eq]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  have one : b.regs.get .rax = addr 1 := by rw [eq,Cpu.setRip_regs,setReg_q_same]; rfl
  obtain ⟨C,w⟩ := setFlag ha 30 1 b c B hc one
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha 1 35 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha 1) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  have tail := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => good e
  | d, k+1 =>
    (e.base+addr 2,readLeft) :: (e.base+addr 6,cmpRight) :: (e.base+addr 10,differ) ::
    (if u64At m (a.left+d) = u64At m (a.right+d) then
       (e.base+addr 12,bump) :: (e.base+addr 16,checkEnd) :: (e.base+addr 23,again) ::
         path e m a (d+8) k
     else bad e)

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => exitData e a
  | d, k+1 =>
    ⟨false,addr (a.left+d),8⟩ :: ⟨false,addr (a.right+d),8⟩ ::
    (if u64At m (a.left+d) = u64At m (a.right+d) then items e m a (d+8) k else exitData e a)

private def Chain (e : Env) (m : Memory) (a : Args) (d k : Nat) : Prop :=
  ∀ s, At e s (if d < 128 then 2 else 25) e.cpu.mem → s.regs.get .rcx = addr d →
    Runs e a s (if ConsensusEquality.words m (a.left+d) (a.right+d) k then 1 else 0)
      (path e m a d k) (items e m a d k)

private theorem readStep {s : Cpu} (h : s.ms = none) :
    X86.step readLeft s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rcx))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readLeft,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem cmpStep {s : Cpu} (h : s.ms = none) :
    X86.step cmpRight s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpRight,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem bumpStep {s b : Cpu} {e : Env} (h : At e s 12 e.cpu.mem)
    (hb : b = step bump s) :
    At e b 16 e.cpu.mem ∧ b.regs.get .rcx = s.regs.get .rcx + 8 := by
  have live : Live s := h.live
  rw [hb,bump,step_add_reg_op .q .rcx false (.imm 8) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]


private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (d k : Nat) (fits : d+8 ≤ 128) (next : Chain e m a (d+8) k)
    (s b c t : Cpu) (h : At e s 12 e.cpu.mem) (index : s.regs.get .rcx = addr d)
    (hb : b = step bump s) (hc : c = step checkEnd b) (ht : t = step again c) :
    Runs e a s (if ConsensusEquality.words m (a.left+(d+8)) (a.right+(d+8)) k then 1 else 0)
      ((e.base+addr 12,bump) :: (e.base+addr 16,checkEnd) :: (e.base+addr 23,again) ::
        path e m a (d+8) k) (items e m a (d+8) k) := by
  obtain ⟨B,ix⟩ := bumpStep h hb
  rw [index,show addr d + 8 = addr (d+8) from (BitVec.ofNat_add ..).symm] at ix
  have cmp := X86.step_cmp_reg_imm (s := b) (len := 7) .q .rcx 128 B.live
  change step checkEnd b = _ at cmp
  have C : At e c 23 e.cpu.mem := by
    rw [hc,cmp]
    exact B.same (len := 7) B.live rfl rfl (fun _ _ _ => rfl) rfl rfl
  have flag : Cc.b.eval c.flags = decide (d+8 < 128) := by
    rw [hc,cmp]
    simp only [getReg_q,trunc_q]
    change Cc.b.eval (Flags.sub .q (b.regs.get .rcx) 128 b.flags) = _
    simp only [ccBelow,ix,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d+8 < 2^64)]
    rfl
  have fall : c.rip + addr 2 = e.base + addr 25 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + (-23) = e.base + addr 2 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + (-23)) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨2,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if d+8 < 128 then e.base+addr 2 else e.base+addr 25} := by
    rw [ht,again,step_jcc .b _ C.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if d+8 < 128 then 2 else 25) e.cpu.mem := by
    rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp
  have ix' : t.regs.get .rcx = addr (d+8) := by rw [eq,hc,cmp]; exact ix
  have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl (next t T ix')
  have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl u
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl v

private theorem compare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (d : Nat) (fit : d+8 ≤ 128) (s b c t : Cpu) (h : At e s 2 e.cpu.mem)
    (index : s.regs.get .rcx = addr d)
    (hb : b = step readLeft s) (hc : c = step cmpRight b) (ht : t = step differ c) :
    At e b 6 e.cpu.mem ∧ At e c 10 e.cpu.mem ∧
    accessOf readLeft s = [⟨false,addr (a.left+d),8⟩] ∧
    accessOf cmpRight b = [⟨false,addr (a.right+d),8⟩] ∧
    t.regs.get .rcx = addr d ∧
    At e t (if u64At m (a.left+d) = u64At m (a.right+d) then 12 else 36) e.cpu.mem := by
  have B : At e b 6 e.cpu.mem := by
    rw [hb,readStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 10 e.cpu.mem := by
    rw [hc,cmpStep B.live]
    exact B.same (len := 4) B.live rfl rfl (fun _ _ _ => rfl) rfl rfl
  have ix : b.regs.get .rcx = addr d := by rw [hb,readStep h.live]; exact index
  have pl : s.regs.get .rdi + s.regs.get .rcx = addr (a.left+d) := by
    have l : e.cpu.regs.get .rdi = addr a.left := ha.2.argValues 0 (by simp [argsList,ConsensusEquality.argsList])
    rw [h.regs _ (by decide) (by decide),l,index,← BitVec.ofNat_add]
  have pr : b.regs.get .rsi + b.regs.get .rcx = addr (a.right+d) := by
    have r : e.cpu.regs.get .rsi = addr a.right := ha.2.argValues 1 (by simp [argsList,ConsensusEquality.argsList])
    rw [B.regs _ (by decide) (by decide),r,ix,← BitVec.ofNat_add]
  have x : b.regs.get .rax = addr (u64At m (a.left+d)) := by
    rw [hb,readStep h.live,Cpu.setRip_regs,setReg_q_same,pl,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.left+d) 8 by have := he.leftFit; unfold Fits at this ⊢; omega)
  have y : b.mem.readSize .q (b.regs.get .rsi+b.regs.get .rcx) = addr (u64At m (a.right+d)) := by
    rw [pr,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.right+d) 8 by have := he.rightFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ne.eval c.flags = !decide (u64At m (a.left+d) = u64At m (a.right+d)) := by
    rw [hc,cmpStep B.live,x,y]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    have inj (u v : Nat) (hu : u < 2^64) (hv : v < 2^64) : addr u = addr v ↔ u = v := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv]
    simp only [cc_eq,inj _ _ (SeenSize.u64At_lt _ _) (SeenSize.u64At_lt _ _)]
  have fall : c.rip + addr 2 = e.base + addr 12 := by rw [C.pc,BitVec.add_assoc]; rfl
  have jump : c.rip + addr 2 + 24 = e.base + addr 36 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (c.rip + addr 2 + 24) = true := by
    rw [jump]
    exact ((loaded ha C).2 ⟨36,by rw [bodySize]; decide⟩).1
  have eq : t = {c with rip := if u64At m (a.left+d) = u64At m (a.right+d)
        then e.base+addr 12 else e.base+addr 36} := by
    rw [ht,differ,step_jcc .ne _ C.live (fun _ => canon)]
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,ite_not,
      show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  refine ⟨B,C,?_,?_,?_,?_⟩
  · simp [readLeft,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,pl]
  · simp [cmpRight,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,pr]
  · rw [eq,hc,cmpStep B.live]; exact ix
  · rw [eq]
    refine ⟨C.live,?_,C.memory,C.regs,C.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact C.fp


private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (d k : Nat) (fits : d+8*k = 128) : Chain e m a d k := by
  induction k generalizing d with
  | zero =>
    intro s h _
    rw [ite_eq_right (by omega : ¬d < 128)] at h
    exact matched he ha s h
  | succ k ih =>
    intro s h ix
    rw [ite_eq_left (by omega : d < 128)] at h
    obtain ⟨b,hb⟩ : ∃ b, b = step readLeft s := ⟨_,rfl⟩
    obtain ⟨c,hc⟩ : ∃ c, c = step cmpRight b := ⟨_,rfl⟩
    obtain ⟨t,ht⟩ : ∃ t, t = step differ c := ⟨_,rfl⟩
    obtain ⟨B,C,l,r,index,T⟩ := compare he ha d (by omega) s b c t h ix hb hc ht
    rw [path,items,ConsensusEquality.words]
    by_cases same : u64At m (a.left+d) = u64At m (a.right+d)
    · rw [ite_eq_left same] at T
      rw [ite_eq_left same,ite_eq_left same,decide_eq_true same,Bool.true_and,Nat.add_assoc,Nat.add_assoc]
      have tail := advance ha d k (by omega) (ih (d+8) (by omega)) t _ _ _ T index rfl rfl rfl
      have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
      have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl r u
      exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl l v
    · rw [ite_eq_right same] at T
      rw [ite_eq_right same,ite_eq_right same,decide_eq_false same,Bool.false_and]
      have tail := mismatch he ha t T
      have u := prepend ha C (loaded ha C) rfl (by decide) ht rfl rfl rfl (items := []) rfl tail
      have v := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl r u
      exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl l v

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,start) :: path e m a 0 16

def accesses (e : Env) (m : Memory) (a : Args) := items e m a 0 16

private theorem clearIndex {s : Cpu} (h : s.ms = none) :
    let t := step start s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 2 ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rcx = 0 ∧ (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) ∧
    floatingState t = floatingState s := by
  have heq : X86.step start s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rcx 0).setRip
        (s.rip + 2#64) := by
    have live : s.stopped = false := by simp [Cpu.stopped,h]
    simp [step,start,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
      Value.trunc,BitVec.zero_and]
  dsimp only
  rw [heq]
  refine ⟨h,rfl,rfl,rfl,?_,?_,rfl⟩
  · simp [Cpu.setRip_regs,Cpu.setReg,Value.writeView,Value.trunc,BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs,Cpu.setReg,regs_set_ne _ .rcx g hg.symm]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step start e.cpu := ⟨_,rfl⟩
  have pre := clearIndex h.live
  change (step start e.cpu).ms = none ∧ _ at pre
  rw [← hb] at pre
  obtain ⟨l,mem,pc,df,zero,regs,fp⟩ := pre
  have B : At e b 2 e.cpu.mem := h.same (len := 2) l pc mem (fun g _ hg => regs g hg) df fp
  have tail := loop he ha 0 16 rfl b B zero
  rw [ref_eq]
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl tail

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)


private theorem allowed (e : Env) (m : Memory) (a : Args)
    (k d : Nat) (fit : d+8*k ≤ 128) (x : DataAccess) (h : x ∈ items e m a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      ∃ i, i+8 ≤ 128 ∧ (x = ⟨false,addr (a.left+i),8⟩ ∨ x = ⟨false,addr (a.right+i),8⟩) := by
  induction k generalizing d with
  | zero =>
    simp [items,exitData] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  | succ k ih =>
    rw [items,List.mem_cons,List.mem_cons] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr ⟨d,by omega,Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨d,by omega,Or.inr h⟩)
    · split at h
      · exact ih (d+8) (by omega) h
      · simp [exitData] at h
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e m a 16 0 (by decide) x hraw with rfl | rfl | ⟨d,fit,rfl | rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.leftFit (by omega : d+j < 128))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.rightFit (by omega : d+j < 128))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn



private theorem pathSize (e : Env) (m : Memory) (a : Args) (k d : Nat) :
    (path e m a d k).length ≤ 6*k+4 := by
  induction k generalizing d with
  | zero => exact Nat.le_refl 4
  | succ k ih =>
    rw [path]
    split
    · simp only [List.length_cons]; have := ih (d+8); omega
    · simp [bad]; omega

private theorem valueFits (m : Memory) (a : Args) : ref m a < 2^64 := by
  rw [ref_eq]
  split <;> decide

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := Nat.succ_le_succ (pathSize e m a 16 0)
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h := valueFits m a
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
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have aux (k d : Nat) (fit : d+8*k ≤ 128) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,good,exitData,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have l : u64At m₁ (a.left+d) = u64At m₂ (a.left+d) := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        apply hm _ _ (fun h => h)
        rw [Nat.add_assoc,show addr (a.left+(d+j)) = addr a.left + addr (d+j) from BitVec.ofNat_add ..]
        exact Or.inl (within_of_add he.leftFit (by omega : d+j < 128))
      have r : u64At m₁ (a.right+d) = u64At m₂ (a.right+d) := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        apply hm _ _ (fun h => h)
        rw [Nat.add_assoc,show addr (a.right+(d+j)) = addr a.right + addr (d+j) from BitVec.ofNat_add ..]
        exact Or.inr (within_of_add he.rightFit (by omega : d+j < 128))
      obtain ⟨pt,dt⟩ := ih (d+8) (by omega)
      simp only [path,items,l,r,pt,dt,bad,exitData,hp.1,hp.2.2.2.2.2.1,and_self]
  obtain ⟨pt,dt⟩ := aux 16 0 (by decide)
  exact ⟨by rw [trace,trace,pt,hp.1],dt⟩

theorem publicTrace : spec.PublicTrace (machine) := by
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

abbrev ControlTrace : Prop := Lantern.Reference.ProduceSameData.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, .gloas, 0x20038, 0x22000, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.left)).set .rsi (addr args.right)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
    · intro i hi; simp only [argsList, ConsensusEquality.argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 128 p ∨ Within 0x22000 128 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_produce_same_data
