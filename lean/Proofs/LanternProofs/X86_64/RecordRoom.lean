import LanternReference.GetMaxPayloadGasLimit
import LanternReference.RecordRoom
import LanternModels.X86_64.lantern_record_roomImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.RecordRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RecordRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_record_room.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 7*a.count+10

private def clearPos : Instr := ⟨.mov .d (.reg .rcx) (.imm 0), 5⟩
private def countCmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private def atEnd : Instr := ⟨.jcc .e 15, 2⟩
private def readKey : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private def shiftRow : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩
private def shiftPos : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-20)), 2⟩
private def getCap : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rsi, disp := 8 }), 4⟩
private abbrev rejectCode : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private abbrev cmpOp : Instr := ⟨.bin .cmp .q (.reg .rdi) (.reg .rcx), 3⟩
private abbrev below (delta : Val) : Instr := ⟨.jcc .b delta, 2⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, clearPos, [0xb9, 0x00, 0x00, 0x00, 0x00]),
   (7, countCmp, [0x48, 0x3b, 0x06]),
   (10, atEnd, [0x74, 0x0f]),
   (12, readKey, [0x4c, 0x8b, 0x07]),
   (15, shiftRow, [0x4c, 0x01, 0xc7]),
   (18, shiftPos, [0x4c, 0x01, 0xc1]),
   (21, bump, [0x48, 0x83, 0xc0, 0x01]),
   (25, again, [0xeb, 0xec]),
   (27, getCap, [0x48, 0x8b, 0x7e, 0x08]),
   (31, rejectCode, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (36, cmpOp, [0x48, 0x39, 0xcf]),
   (39, below 2, [0x72, 0x02]),
   (41, zeroStatus, [0x31, 0xc0]),
   (43, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 44 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → t.regs.get g = s.regs.get g)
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

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem getCapStep {s : Cpu} (h : s.ms = none) :
    X86.step getCap s =
      (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .rsi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getCap, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem doReject (s : Cpu) (live : Live s) :
    step rejectCode s = (s.setReg .q .rax 1).setRip (s.rip + 5) := by
  unfold rejectCode; rw [step_mov_reg_imm .d .rax _ live]; rfl

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

private def Runs (e : Env) (s : Cpu) (status : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = status ∧
    machine.returned e f ∧ f.mem = e.cpu.mem ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} (h : At e s i e.cpu.mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)

private theorem leave {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {u : Cpu} (p : At e u 43 e.cpu.mem) {status : Nat} (v : (u.regs.get .rax).toNat = status) :
    Runs e u status [(e.base+addr 43,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : u.mem.readSize .q (u.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
  have can : canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr u
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 u p.live can
  have statusEq : (f.regs.get .rax).toNat = status := by
    exact (congrArg BitVec.toNat (gf .rax (by decide))).trans v
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem, ?_, ?_, dff.trans p.direction⟩
    · exact spf.trans (congrArg (· + 8) p.sp)
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdi ∧ g ≠ .r8 := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  refine ⟨f,?_,rfl,statusEq,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (loaded ha p) p.pc rfl (by rw [bodySize]; decide)) (.nil _)
  · rw [← p.sp]; rfl
  · intro z hz
    simp only [observe,List.map_cons,List.map_nil,List.mem_singleton] at hz
    rw [hz]; exact p.sp

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (h : At e s i e.cpu.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 44) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e t n rest remaining) :
    Runs e s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 (loaded ha h) h.pc found (by rw [bodySize]; exact fits)) ?_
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

private theorem branch {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (h : At e s i e.cpu.mem) (delta : Val)
    (ht : t = step (below delta) s)
    (offset : addr (i+2) + delta = addr 43) (P : Prop) [Decidable P]
    (flag : Cc.b.eval s.flags = decide P) :
    At e t (if P then 43 else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have jump : s.rip + addr 2 + delta = e.base + addr 43 := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [jump]; exact ((loaded ha h).2 ⟨43,by rw [bodySize];decide⟩).1
  rw [ht,below,step_jcc .b delta h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,jump,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  split <;> rfl

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (a.query+8),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private def endLog (e : Env) (a : Args) : Log :=
  (e.base+27,getCap)::(e.base+31,rejectCode)::(e.base+36,cmpOp)::(e.base+39,below 2)::
    (if a.cap < a.bytes then [(e.base+43,returnInstr)]
     else [(e.base+41,zeroStatus),(e.base+43,returnInstr)])

private theorem readStep {s : Cpu} (h : s.ms = none) :
    X86.step readKey s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem countCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step countCmp s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,countCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem bumpStep {s b : Cpu} {e : Env} (h : At e s 21 e.cpu.mem)
    (hb : b = step bump s) :
    At e b 25 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 := by
  have live : Live s := h.live
  rw [hb,bump,step_add_reg_op .q .rax false (.imm 1) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]

private theorem clearPosStep {s : Cpu} (h : s.ms = none) :
    X86.step clearPos s = (s.setReg .q .rcx 0).setRip (s.rip+5) := by
  rw [clearPos,step_mov_reg_imm .d .rcx _ h];rfl

private theorem shiftRowStep {s : Cpu} (h : s.ms = none) :
    X86.step shiftRow s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .r8) s.flags)).setReg .q .rdi
        (s.regs.get .rdi + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,shiftRow,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private theorem shiftPosStep {s : Cpu} (h : s.ms = none) :
    X86.step shiftPos s =
      ((s.setFlags (Flags.add .q (s.regs.get .rcx) (s.regs.get .r8) s.flags)).setReg .q .rcx
        (s.regs.get .rcx + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,shiftPos,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 25 e.cpu.mem) (ht : t = step again s) :
    At e t 7 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-20) = e.base + addr 7 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-20)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨7,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-20) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private def path (e : Env) (a : Args) : Nat → Log
  | 0 => (e.base+7,countCmp)::(e.base+10,atEnd)::endLog e a
  | n+1 => (e.base+7,countCmp)::(e.base+10,atEnd)::(e.base+12,readKey)::
    (e.base+15,shiftRow)::(e.base+18,shiftPos)::(e.base+21,bump)::(e.base+25,again)::path e a n

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => ⟨false,addr a.query,8⟩ :: exitData e a
  | i, n+1 => ⟨false,addr a.query,8⟩ :: ⟨false,addr (atIndex m a i),8⟩ :: items e m a (i+1) n

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ s, At e s 7 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rdi = addr (atIndex m a i) →
    s.regs.get .rcx = addr (position m a i) → Runs e s (status a) (path e a n) (items e m a i n)

private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))


private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (nextRun : Chain e m a (i+1) n)
    (s4 : Cpu) (h4 : At e s4 12 e.cpu.mem)
    (ix : s4.regs.get .rax = addr i) (ptr : s4.regs.get .rdi = addr (atIndex m a i))
    (pos : s4.regs.get .rcx = addr (position m a i)) :
    Runs e s4 (status a) ((e.base+12,readKey)::(e.base+15,shiftRow)::(e.base+18,shiftPos)::
      (e.base+21,bump)::(e.base+25,again)::path e a n)
      (⟨false,addr (atIndex m a i),8⟩ :: items e m a (i+1) n) := by
  obtain ⟨s5,w4⟩ : ∃ t, t = step readKey s4 := ⟨_,rfl⟩
  have h5 : At e s5 15 e.cpu.mem := by
    rw [w4,readStep h4.live]
    refine h4.same (len := 3) h4.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s6,w5⟩ : ∃ t, t = step shiftRow s5 := ⟨_,rfl⟩
  have h6 : At e s6 18 e.cpu.mem := by
    rw [w5,shiftRowStep h5.live]
    refine h5.same (len := 3) h5.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s7,w6⟩ : ∃ t, t = step shiftPos s6 := ⟨_,rfl⟩
  have h7 : At e s7 21 e.cpu.mem := by
    rw [w6,shiftPosStep h6.live]
    refine h6.same (len := 3) h6.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s8,w7⟩ : ∃ t, t = step bump s7 := ⟨_,rfl⟩
  obtain ⟨s9,w8⟩ : ∃ t, t = step again s8 := ⟨_,rfl⟩
  obtain ⟨h8,inc⟩ := bumpStep h7 w7
  obtain ⟨h9,regs⟩ := back ha h8 w8
  have obs4 : accessOf readKey s4 = [⟨false,addr (atIndex m a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readKey,Ea.addr,Ea.offset,ptr]
  have len : s5.regs.get .r8 = addr (u64At m (atIndex m a i)) := by
    rw [w4,readStep h4.live]
    change s4.mem.readSize .q (s4.regs.get .rdi) = _
    rw [ptr,h4.memory]
    apply readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
    have fit := he.tableFit
    have := he.prefix.fit lt
    unfold Fits at fit ⊢
    unfold atIndex
    omega
  have rg : s9.regs.get .rdi = s5.regs.get .rdi + s5.regs.get .r8 ∧
      s9.regs.get .rcx = s5.regs.get .rcx + s5.regs.get .r8 := by
    rw [regs,w7,bump,step_add_reg_op .q .rax false _ h7.live rfl,
      w6,shiftPosStep h6.live,w5,shiftRowStep h5.live]
    exact ⟨rfl,rfl⟩
  have addr5 : s5.regs.get .rdi = addr (atIndex m a i) := by rw [w4,readStep h4.live];exact ptr
  have pos5 : s5.regs.get .rcx = addr (position m a i) := by rw [w4,readStep h4.live];exact pos
  have ix7 : s7.regs.get .rax = addr i := by
    rw [w6,shiftPosStep h6.live,w5,shiftRowStep h5.live,w4,readStep h4.live];exact ix
  have tail := nextRun s9 h9
    (by rw [regs,inc,ix7];exact (BitVec.ofNat_add ..).symm)
    (by rw [rg.1,addr5,len,← BitVec.ofNat_add,nextIndex])
    (by rw [rg.2,pos5,len,← BitVec.ofNat_add,← Lantern.Reference.RecordRoom.next])
  have tail8 := prepend ha h8 rfl (by decide) w8 rfl rfl rfl (items := []) rfl tail
  have tail7 := prepend ha h7 rfl (by decide) w7 rfl rfl rfl (items := []) rfl tail8
  have tail6 := prepend ha h6 rfl (by decide) w6 rfl rfl rfl (items := []) rfl tail7
  have tail5 := prepend ha h5 rfl (by decide) w5 rfl rfl rfl (items := []) rfl tail6
  exact prepend ha h4 rfl (by decide) w4 rfl rfl rfl obs4 tail5

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s : Cpu) (p : At e s 27 e.cpu.mem) (pos : s.regs.get .rcx = addr a.bytes) :
    Runs e s (status a) (endLog e a) (exitData e a) := by
  obtain ⟨v,hv⟩ : ∃ v, v = step getCap s := ⟨_,rfl⟩
  have V : At e v 31 e.cpu.mem := by
    rw [hv,getCapStep p.live]
    refine p.same (len := 4) p.live rfl rfl ?_ rfl rfl
    intro g _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  have q := query ha p
  have val : s.mem.readSize .q (s.regs.get .rsi+8) = addr a.cap := by
    rw [q,show addr a.query+8 = addr (a.query+8) from (BitVec.ofNat_add ..).symm,p.memory,← he.capEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs : accessOf getCap s = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getCap,Ea.addr,Ea.offset,q,BitVec.ofNat_add]
  obtain ⟨s6,h6⟩ : ∃ u, u = step rejectCode v := ⟨_,rfl⟩
  have p6 : At e s6 36 e.cpu.mem := by
    rw [h6,doReject _ V.live]
    refine V.same (len := 5) V.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have code6 : s6.regs.get .rax = 1 := by rw [h6,doReject _ V.live];rfl
  have cap : s6.regs.get .rdi = addr a.cap := by rw [h6,doReject _ V.live,hv,getCapStep p.live,val];rfl
  have sum : s6.regs.get .rcx = addr a.bytes := by rw [h6,doReject _ V.live,hv,getCapStep p.live];exact pos
  obtain ⟨s7,h7⟩ : ∃ s, s = step cmpOp s6 := ⟨_,rfl⟩
  have cmp := step_cmp_reg_reg .q .rdi .rcx (len := 3) (show Live s6 from p6.live)
  have p7 : At e s7 39 e.cpu.mem := by
    rw [h7,cmpOp,cmp]
    exact p6.same (len := 3) p6.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have flag7 : Cc.b.eval s7.flags = decide (a.cap < a.bytes) := by
    rw [h7,cmpOp,cmp]
    change Cc.b.eval (Flags.sub .q (s6.getReg .q .rdi) (s6.getReg .q .rcx) s6.flags) = _
    rw [ccBelow,getReg_q,getReg_q,cap,sum]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.bytesBound,Nat.mod_eq_of_lt (capBound he)]
  obtain ⟨s8,h8⟩ : ∃ s, s = step (below 2) s7 := ⟨_,rfl⟩
  obtain ⟨p8,regs8⟩ := branch ha p7 2 h8 rfl (a.cap < a.bytes) flag7
  have code8 : s8.regs.get .rax = 1 := by rw [regs8,h7,cmpOp,cmp];exact code6
  unfold endLog status
  by_cases short : a.cap < a.bytes
  · simp only [ite_eq_left short] at p8 ⊢
    have last := leave ha p8 (status := 1) (by rw [code8];rfl)
    have w7 := prepend ha p7 (op := (below 2)) rfl (by decide) h8 rfl rfl rfl (items := []) rfl last
    have w6 := prepend ha p6 (op := cmpOp) rfl (by decide) h7 rfl rfl rfl (items := []) rfl w7
    have w5 := prepend ha V (op := rejectCode) rfl (by decide) h6 rfl rfl rfl (items := []) rfl w6
    exact prepend ha p (op := getCap) rfl (by decide) hv rfl rfl rfl obs w5
  · simp only [ite_eq_right short] at p8 ⊢
    obtain ⟨s9,h9⟩ : ∃ s, s = step zeroStatus s8 := ⟨_,rfl⟩
    obtain ⟨p9,v9⟩ := zeroed p8 h9
    have last := leave ha p9 (status := 0) (by rw [v9];rfl)
    have w8 := prepend ha p8 (op := zeroStatus) rfl (by decide) h9 rfl rfl rfl (items := []) rfl last
    have w7 := prepend ha p7 (op := (below 2)) rfl (by decide) h8 rfl rfl rfl (items := []) rfl w8
    have w6 := prepend ha p6 (op := cmpOp) rfl (by decide) h7 rfl rfl rfl (items := []) rfl w7
    have w5 := prepend ha V (op := rejectCode) rfl (by decide) h6 rfl rfl rfl (items := []) rfl w6
    exact prepend ha p (op := getCap) rfl (by decide) hv rfl rfl rfl obs w5

private theorem check {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n : Nat) (total : i+n = a.count)
    (nextRun : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro s2 h2 ix ptr pos
  obtain ⟨s3,w2⟩ : ∃ t, t = step countCmp s2 := ⟨_,rfl⟩
  have h3 : At e s3 10 e.cpu.mem := by
    rw [w2,countCmpStep h2.live]
    exact h2.same (len := 3) h2.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have q := query ha h2
  have v : s2.mem.readSize .q (s2.regs.get .rsi) = addr a.count := by
    rw [q,h2.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (by have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs2 : accessOf countCmp s2 = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,countCmp,Ea.addr,Ea.offset,q]
  have flag : Cc.e.eval s3.flags = decide (i = a.count) := by
    rw [w2,countCmpStep h2.live,ix,v]
    change Cc.e.eval (Flags.sub .q _ _ _) = _
    have bound := countBound he
    have : i ≤ a.count := by omega
    have eq : addr (i) = addr a.count ↔ i = a.count := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt bound]
    simp only [cc_eq,eq]
  obtain ⟨s4,w3⟩ : ∃ t, t = step atEnd s3 := ⟨_,rfl⟩
  have fall : s3.rip + addr 2 = e.base + addr 12 := by rw [h3.pc,BitVec.add_assoc]; rfl
  have jump : s3.rip + addr 2 + 15 = e.base + addr 27 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s3.rip + addr 2 + 15) = true := by
    rw [jump]
    exact ((loaded ha h3).2 ⟨27,by rw [bodySize]; decide⟩).1
  have eq : s4 = {s3 with rip := if i = a.count then e.base+addr 27 else e.base+addr 12} := by
    rw [w3,atEnd,step_jcc .e _ h3.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h4 : At e s4 (if i = a.count then 27 else 12) e.cpu.mem := by
    rw [eq]
    refine ⟨h3.live,?_,h3.memory,h3.regs,h3.direction,h3.fp⟩
    split <;> rfl
  have regs : s4.regs = s3.regs := by rw [eq]
  have r4 : s4.regs = s2.regs := by rw [regs,w2,countCmpStep h2.live];rfl
  cases n with
  | zero =>
    have last : i = a.count := by omega
    rw [ite_eq_left (show i = a.count from last)] at h4
    rw [path,items]
    have tail := finish he ha s4 h4 (by rw [r4,pos,last,he.prefix.last])
    have tail3 := prepend ha h3 rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 rfl (by decide) w2 rfl rfl rfl obs2 tail3
  | succ k =>
    have lt : i < a.count := by omega
    rw [ite_eq_right (show i ≠ a.count by omega)] at h4
    rw [path,items]
    have tail := advance he ha i k lt (nextRun k rfl) s4 h4 (by rw [r4,ix]) (by rw [r4,ptr]) (by rw [r4,pos])
    have tail3 := prepend ha h3 rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h2 rfl (by decide) w2 rfl rfl rfl obs2 tail3

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check he ha i 0 total (by intro k hk;omega)
  | succ k ih =>
    apply check he ha i (k+1) total
    intro j eq
    have : j = k := by omega
    subst j
    exact ih (i+1) (by omega)

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+0,zeroStatus)::(e.base+2,clearPos)::path e a a.count

def accesses (e : Env) (m : Memory) (a : Args) := items e m a 0 a.count

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e e.cpu (status a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus e.cpu := ⟨_,rfl⟩
  obtain ⟨B,zero⟩ := zeroed h hb
  have row : b.regs.get .rdi = addr (atIndex m a 0) := by
    obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 e.cpu h.live
    rw [hb,show (step zeroStatus e.cpu).regs.get .rdi = e.cpu.regs.get .rdi from regs .rdi (by decide)]
    simp only [atIndex,position,Nat.add_zero]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨c,hc⟩ : ∃ c, c = step clearPos b := ⟨_,rfl⟩
  have C : At e c 7 e.cpu.mem := by
    rw [hc,clearPosStep B.live]
    refine B.same (len := 5) B.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | contradiction
  have tail := loop he ha a.count 0 (Nat.zero_add _) c C
    (by rw [hc,clearPosStep B.live];exact zero)
    (by rw [hc,clearPosStep B.live];exact row) (by rw [hc,clearPosStep B.live];rfl)
  have rest := prepend ha B rfl (by decide) hc rfl rfl rfl (items := []) rfl tail
  exact prepend ha h rfl (by decide) hb rfl rfl rfl (items := []) rfl rest

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (k d : Nat) (fit : d+k = a.count) (x : DataAccess) (h : x ∈ items e m a d k) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
      (∃ j, j+8 ≤ a.bytes ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      ∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  induction k generalizing d with
  | zero =>
    simp only [items,exitData,List.mem_cons,List.mem_singleton] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr ⟨0,by decide,h⟩)
    · exact Or.inr (Or.inr ⟨8,by decide,h⟩)
    · exact Or.inl (List.mem_singleton.mp (List.mem_cons.mpr h))
  | succ k ih =>
    rw [items,List.mem_cons,List.mem_cons] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr ⟨0,by decide,h⟩)
    · exact Or.inr (Or.inl ⟨position m a d,he.prefix.fit (by omega),h⟩)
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


  rcases allowed e m a he a.count 0 (by omega) x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.bytes))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 16))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (a : Args) (n : Nat) : (path e a n).length ≤ 7*n+8 := by
  induction n with
  | zero => simp [path,endLog];split <;> simp
  | succ n ih =>
    rw [path]
    simp only [List.length_cons]
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := execution e m a he ha
  have kept : f.mem.read = m := by rw [mem]; exact funext ha.2.memory
  refine ⟨⟨f, project e f (trace e m a), ⟨trace e m a, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := ⟨hs.trans (ref_eq he).symm,kept⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => congrFun kept q
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by
              change stackUse e _ ≤ 8
              rw [stackExact hsp (by unfold trace; simp [observe])]
              exact Nat.le_refl _
            steps := by
              change (trace e m a).length ≤ stepBound m a
              have := pathSize e a a.count
              simp only [trace,stepBound,List.length_cons]
              omega }, habi⟩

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

  have same := positionsAgree he (m' := m₂) (fun p h => hm p (Or.inl h) (fun h => h))
  have log (n : Nat) : path e₁ a n = path e₂ a n := by
    induction n with
    | zero => simp only [path,endLog,hp.1]
    | succ n ih => simp only [path,hp.1,ih]
  have aux (n i : Nat) (fit : i+n = a.count) :
      items e₁ m₁ a i n = items e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [items,exitData,hp.2.2.2.2.2.1]
    | succ n ih => simp only [items,same i (by omega),ih (i+1) (by omega)]
  simp only [trace,accesses,hp.1,log,aux (a.count) 0 (by omega),and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.RecordRoom.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query))).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel) | exact ⟨rfl,by intro i hi;change i < 0 at hi;omega⟩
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 16 p); unfold Within; omega
      · exact fun h => h
    · intro p hp;exact False.elim hp

end Lantern.X86_64.RecordRoom
