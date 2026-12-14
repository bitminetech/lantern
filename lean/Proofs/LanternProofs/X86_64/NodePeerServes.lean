import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodePeerServes
import LanternModels.X86_64.lantern_node_peer_servesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodePeerServes

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePeerServes Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


def imageBytes : Preset → ByteArray
  | .mainnet => lantern_node_peer_serves.bytes0
  | .minimal => lantern_node_peer_serves.bytes1

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 15

private def statusBit : Instr := ⟨.bin .test .q (.mem {base := some .rdi, disp := 16}) (.imm 1), 8⟩
private abbrev jump (cc : Cc) (delta : Val) : Instr := ⟨.jcc cc delta, 2⟩
private def loadSlot : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩
private def lower : Instr := ⟨.bin .cmp .q (.reg .rsi) (.mem {base := some .rdi, disp := 112}), 4⟩
private def loadHead : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 104}), 4⟩
private def advance (p : Preset) : Instr := ⟨.bin .add .q (.reg .rcx) (.imm (addr (epoch p))), 4⟩
private def upper : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩
private def accept : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, statusBit, [0x48, 0xf7, 0x47, 0x10, 0x01, 0x00, 0x00, 0x00]),
   (10, jump .e 29, [0x74, 0x1d]),
   (12, loadSlot, [0x48, 0x8b, 0x36]),
   (15, lower, [0x48, 0x3b, 0x77, 0x70]),
   (19, jump .b 20, [0x72, 0x14]),
   (21, loadHead, [0x48, 0x8b, 0x4f, 0x68]),
   (25, advance p, [0x48, 0x83, 0xc1, UInt8.ofNat (epoch p)]),
   (29, jump .b 5, [0x72, 0x05]),
   (31, upper, [0x48, 0x39, 0xf1]),
   (34, jump .b 5, [0x72, 0x05]),
   (36, accept, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (41, publish, [0x48, 0x89, 0x02]),
   (44, zeroStatus, [0x31, 0xc0]),
   (46, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 47 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → t.regs.get g = s.regs.get g)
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
    {p : Preset} (h : Image p e) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]


private theorem ccCarry (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q a b f) = decide (a+b < a) := by
  simp only [Cc.eval,Flags.add,Flags.addCF,uval_q,BitVec.lt_def,BitVec.toNat_add]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (2^64 ≤ a.toNat + b.toNat) ↔ ((a.toNat+b.toNat) % 2^64 < a.toNat)
  omega

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image p e) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded (imageBytes a.preset) e.base (output e a v) := by
  have hcode : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 47) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 47)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rsi := by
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

private theorem storeCount {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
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
  [(e.base+41,publish),(e.base+44,zeroStatus),(e.base+46,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 41 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := storeCount ha 41 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 46 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem branch {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) (cc : Cc) (delta : Val)
    (ht : t = step (jump cc delta) s)
    (target : Nat) (ok : target < 47) (offset : addr (i+2) + delta = addr target)
    (P : Prop) [Decidable P] (flag : cc.eval s.flags = decide P) :
    At e t (if P then target else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + delta = e.base + addr target := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [dest]; exact ((loaded ha h).2 ⟨target,by rw [bodySize];exact ok⟩).1
  rw [ht,jump,step_jcc cc delta h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  split <;> rfl


private theorem yes {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (s : Cpu) (h : At e s 36 e.cpu.mem) :
    Runs e a s 1 ((e.base+36,accept)::endLog e) (exitData e a) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step accept s := ⟨_,rfl⟩
  have T : At e t 41 e.cpu.mem := by
    rw [ht,accept,step_mov_reg_imm .d .rax 1 h.live]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _
    simp [hg,Ne.symm hg]
  have v : t.regs.get .rax = addr 1 := by rw [ht,accept,step_mov_reg_imm .d .rax 1 h.live];rfl
  exact prepend ha h (loaded ha h) rfl (by decide) ht rfl rfl rfl (items := []) rfl
    (finish he ha t T 1 v)

private theorem statusStep {s : Cpu} (h : s.ms = none) :
    step statusBit s = {s with
      flags := Flags.logic .q (s.mem.readSize .q (s.regs.get .rdi+16) &&& 1)
        (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}
      rip := s.rip + 8} := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,statusBit,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Cpu.undefBit,Cpu.setRip,Cpu.setFlags]
  rfl

private theorem bitFlag (s : Cpu) (x : Val) :
    Cc.eval .e (Flags.logic .q (x &&& 1) (s.oracle.bits s.oracle.cursor) s.flags) =
      decide (x &&& 1 = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,beq_iff_eq]

private theorem loadSlotStep {s : Cpu} (h : s.ms = none) :
    step loadSlot s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,loadSlot,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem loadHeadStep {s : Cpu} (h : s.ms = none) :
    step loadHead s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi+104))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,loadHead,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem lowerStep {s : Cpu} (h : s.ms = none) :
    step lower s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) (s.mem.readSize .q (s.regs.get .rdi+112)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,lower,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem upperStep {s : Cpu} (h : s.ms = none) :
    step upper s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,upper,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem addEpoch {s b : Cpu} {e : Env} (p : Preset) (h : At e s 25 e.cpu.mem)
    (hb : b = step (advance p) s) :
    At e b 29 e.cpu.mem ∧ b.regs.get .rcx = s.regs.get .rcx + addr (epoch p) ∧
    b.regs.get .rax = s.regs.get .rax ∧ b.regs.get .rsi = s.regs.get .rsi ∧
    Cc.eval .b b.flags = decide (s.regs.get .rcx + addr (epoch p) < s.regs.get .rcx) := by
  rw [hb,advance,step_add_reg_op .q .rcx false (.imm _) h.live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl,rfl,?_⟩
  · intro g _ hg _
    simp [hg,Ne.symm hg]
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]
  · simp only [ccCarry,getReg_q,Cpu.readOperand,trunc_q]


def events (e : Env) (p : Preset) (route : Path) : Log :=
  let done := endLog e
  let yes := (e.base+36,accept)::done
  let last := (e.base+31,upper)::(e.base+34,jump .b 5)::(if route = .late then done else yes)
  let check := (e.base+21,loadHead)::(e.base+25,advance p)::(e.base+29,jump .b 5)::
    (if route = .wrap then yes else last)
  let start := (e.base+12,loadSlot)::(e.base+15,lower)::(e.base+19,jump .b 20)::
    (if route = .early then done else check)
  (e.base+0,zeroStatus)::(e.base+2,statusBit)::(e.base+10,jump .e 29)::
    (if route = .absent then done else start)

def trace (e : Env) (m : Memory) (a : Args) := events e a.preset (path m a)

def memoryLog (e : Env) (a : Args) (route : Path) : List DataAccess :=
  let done := exitData e a
  let check := (⟨false,addr (a.peer+104),8⟩ : DataAccess) :: done
  let start := (⟨false,addr a.slot,8⟩ : DataAccess) :: ⟨false,addr (a.peer+112),8⟩ ::
    (if route = .early then done else check)
  ⟨false,addr (a.peer+16),8⟩ :: (if route = .absent then done else start)

def accesses (e : Env) (m : Memory) (a : Args) := memoryLog e a (path m a)

set_option maxHeartbeats 3000000 in
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  let x := flags m a
  let q := slot m a
  let y := earliest m a
  let z := headSlot m a
  let b := addr (epoch a.preset)
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have peer {i : Nat} {s : Cpu} (h : At e s i e.cpu.mem) : s.regs.get .rdi = addr a.peer :=
    (h.regs .rdi (by decide) (by decide) (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have field {i : Nat} {s : Cpu} (h : At e s i e.cpu.mem) (d : Nat) (ok : d+8 ≤ 240) :
      s.mem.readSize .q (s.regs.get .rdi + addr d) = addr (u64At m (a.peer+d)) := by
    rw [peer h,h.memory,← BitVec.ofNat_add]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (by have := he.peerFit;unfold Fits at *;omega)
  rw [ref_eq,trace,accesses,path,pathOf]
  obtain ⟨s1,h1⟩ : ∃ t, t = step (zeroStatus) s0 := ⟨_,rfl⟩
  obtain ⟨H1,zero1⟩ := zeroed H0 h1
  obtain ⟨s2,h2⟩ : ∃ t, t = step (statusBit) s1 := ⟨_,rfl⟩
  have H2 : At e s2 10 e.cpu.mem := by
    rw [h2,statusStep H1.live]
    exact H1.same (len := 8) H1.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have zero2 : s2.regs.get .rax = 0 := by rw [h2,statusStep H1.live];exact zero1
  have flag : Cc.eval .e s2.flags = decide (x &&& 1 = 0) := by
    rw [h2,statusStep H1.live]
    have f : s1.mem.readSize .q (s1.regs.get .rdi+16) = x := field H1 16 (by decide)
    rw [f];exact bitFlag _ _
  have obs1 : accessOf statusBit s1 = [⟨false,addr (a.peer+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,statusBit,Ea.addr,Ea.offset,peer H1]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s3,h3⟩ : ∃ t, t = step (jump .e 29) s2 := ⟨_,rfl⟩
  obtain ⟨H3,keep3⟩ := branch ha H2 .e 29 h3 41 (by decide) rfl
    (x &&& 1 = 0) flag
  by_cases c2 : x &&& 1 = 0
  · rw [ite_eq_left c2] at H3 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H1 (loaded ha H1) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (loaded ha H2) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha _ H3 0 (by rw [keep3];exact zero2)
  rw [ite_eq_right c2] at H3 ⊢
  have query : s3.regs.get .rsi = addr a.slot := by
    obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s0 H0.live
    rw [keep3,h2,statusStep H1.live]
    change s1.regs.get .rsi = _
    rw [h1,show (step zeroStatus s0).regs.get .rsi = s0.regs.get .rsi from regs .rsi (by decide)]
    exact ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s4,h4⟩ : ∃ t, t = step (loadSlot) s3 := ⟨_,rfl⟩
  have H4 : At e s4 15 e.cpu.mem := by
    rw [h4,loadSlotStep H3.live]
    refine H3.same (len:=3) H3.live rfl rfl ?_ rfl rfl
    intro g _ _ hg
    cases g <;> first | exact (hg rfl).elim | rfl
  have q4 : s4.regs.get .rsi = q := by
    rw [h4,loadSlotStep H3.live,Cpu.setRip_regs,setReg_q_same,query,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.slotFit
  have zero4 : s4.regs.get .rax = 0 := by rw [h4,loadSlotStep H3.live];change s3.regs.get .rax = 0;rw [keep3];exact zero2
  have obs3 : accessOf loadSlot s3 = [⟨false,addr a.slot,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,loadSlot,Ea.addr,Ea.offset,query]
  obtain ⟨s5,h5⟩ : ∃ t, t = step (lower) s4 := ⟨_,rfl⟩
  have H5 : At e s5 19 e.cpu.mem := by
    rw [h5,lowerStep H4.live]
    exact H4.same (len:=4) H4.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have zero5 : s5.regs.get .rax = 0 := by rw [h5,lowerStep H4.live];exact zero4
  have low : Cc.eval .b s5.flags = decide (q < y) := by
    rw [h5,lowerStep H4.live]
    have f : s4.mem.readSize .q (s4.regs.get .rdi+112) = y := field H4 112 (by decide)
    rw [f,q4];exact ccBelow _ _ _
  have obs4 : accessOf lower s4 = [⟨false,addr (a.peer+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,lower,Ea.addr,Ea.offset,peer H4]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s6,h6⟩ : ∃ t, t = step (jump .b 20) s5 := ⟨_,rfl⟩
  obtain ⟨H6,keep6⟩ := branch ha H5 .b 20 h6 41 (by decide) rfl
    (q < y) low
  by_cases c5 : q < y
  · rw [ite_eq_left c5] at H6 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H1 (loaded ha H1) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (loaded ha H2) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H3 (loaded ha H3) rfl (by decide) h4 rfl rfl rfl obs3 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) h5 rfl rfl rfl obs4 ?_
    refine prepend ha H5 (loaded ha H5) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha _ H6 0 (by rw [keep6];exact zero5)
  rw [ite_eq_right c5] at H6 ⊢
  obtain ⟨s7,h7⟩ : ∃ t, t = step (loadHead) s6 := ⟨_,rfl⟩
  have H7 : At e s7 25 e.cpu.mem := by
    rw [h7,loadHeadStep H6.live]
    refine H6.same (len:=4) H6.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    cases g <;> first | exact (hg rfl).elim | rfl
  have z7 : s7.regs.get .rcx = z := by
    rw [h7,loadHeadStep H6.live,Cpu.setRip_regs,setReg_q_same]
    exact field H6 104 (by decide)
  have q7 : s7.regs.get .rsi = q := by
    rw [h7,loadHeadStep H6.live];change s6.regs.get .rsi = q;rw [keep6,h5,lowerStep H4.live];exact q4
  have zero7 : s7.regs.get .rax = 0 := by rw [h7,loadHeadStep H6.live];change s6.regs.get .rax = 0;rw [keep6];exact zero5
  have obs6 : accessOf loadHead s6 = [⟨false,addr (a.peer+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,loadHead,Ea.addr,Ea.offset,peer H6]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨s8,h8⟩ : ∃ t, t = step (advance a.preset) s7 := ⟨_,rfl⟩
  obtain ⟨H8,sum,zero,eqslot,carry⟩ := addEpoch a.preset H7 h8
  rw [z7] at sum carry
  obtain ⟨s9,h9⟩ : ∃ t, t = step (jump .b 5) s8 := ⟨_,rfl⟩
  obtain ⟨H9,keep9⟩ := branch ha H8 .b 5 h9 36 (by decide) rfl
    (z+b < z) carry
  by_cases c8 : z+b < z
  · rw [ite_eq_left c8] at H9 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H1 (loaded ha H1) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (loaded ha H2) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H3 (loaded ha H3) rfl (by decide) h4 rfl rfl rfl obs3 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) h5 rfl rfl rfl obs4 ?_
    refine prepend ha H5 (loaded ha H5) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H6 (loaded ha H6) rfl (by decide) h7 rfl rfl rfl obs6 ?_
    refine prepend ha H7 (loaded ha H7) rfl (by change 25+4 ≤ 47;decide) h8 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H8 (loaded ha H8) rfl (by decide) h9 rfl rfl rfl (items := []) rfl ?_
    exact yes he ha _ H9
  rw [ite_eq_right c8] at H9 ⊢
  obtain ⟨s10,h10⟩ : ∃ t, t = step (upper) s9 := ⟨_,rfl⟩
  have H10 : At e s10 34 e.cpu.mem := by
    rw [h10,upperStep H9.live]
    exact H9.same (len:=3) H9.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have zero10 : s10.regs.get .rax = 0 := by
    rw [h10,upperStep H9.live];change s9.regs.get .rax = 0;rw [keep9,zero,zero7]
  have high : Cc.eval .b s10.flags = decide (z+b < q) := by
    rw [h10,upperStep H9.live,keep9,sum,eqslot,q7];exact ccBelow _ _ _
  obtain ⟨s11,h11⟩ : ∃ t, t = step (jump .b 5) s10 := ⟨_,rfl⟩
  obtain ⟨H11,keep11⟩ := branch ha H10 .b 5 h11 41 (by decide) rfl
    (z+b < q) high
  by_cases c10 : z+b < q
  · rw [ite_eq_left c10] at H11 ⊢
    refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H1 (loaded ha H1) rfl (by decide) h2 rfl rfl rfl obs1 ?_
    refine prepend ha H2 (loaded ha H2) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H3 (loaded ha H3) rfl (by decide) h4 rfl rfl rfl obs3 ?_
    refine prepend ha H4 (loaded ha H4) rfl (by decide) h5 rfl rfl rfl obs4 ?_
    refine prepend ha H5 (loaded ha H5) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H6 (loaded ha H6) rfl (by decide) h7 rfl rfl rfl obs6 ?_
    refine prepend ha H7 (loaded ha H7) rfl (by change 25+4 ≤ 47;decide) h8 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H8 (loaded ha H8) rfl (by decide) h9 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H9 (loaded ha H9) rfl (by decide) h10 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha H10 (loaded ha H10) rfl (by decide) h11 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha _ H11 0 (by rw [keep11];exact zero10)
  rw [ite_eq_right c10] at H11 ⊢
  refine prepend ha H0 (loaded ha H0) rfl (by decide) h1 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H1 (loaded ha H1) rfl (by decide) h2 rfl rfl rfl obs1 ?_
  refine prepend ha H2 (loaded ha H2) rfl (by decide) h3 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (loaded ha H3) rfl (by decide) h4 rfl rfl rfl obs3 ?_
  refine prepend ha H4 (loaded ha H4) rfl (by decide) h5 rfl rfl rfl obs4 ?_
  refine prepend ha H5 (loaded ha H5) rfl (by decide) h6 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (loaded ha H6) rfl (by decide) h7 rfl rfl rfl obs6 ?_
  refine prepend ha H7 (loaded ha H7) rfl (by change 25+4 ≤ 47;decide) h8 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (loaded ha H8) rfl (by decide) h9 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H9 (loaded ha H9) rfl (by decide) h10 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H10 (loaded ha H10) rfl (by decide) h11 rfl rfl rfl (items := []) rfl ?_
  exact yes he ha _ H11

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)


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
  have shape : x = ⟨false,addr (a.peer+16),8⟩ ∨ x = ⟨false,addr a.slot,8⟩ ∨
      x = ⟨false,addr (a.peer+112),8⟩ ∨ x = ⟨false,addr (a.peer+104),8⟩ ∨ x ∈ exitData e a := by
    unfold accesses at hraw
    generalize path m a = route at hraw
    cases route <;> simp [memoryLog] at hraw <;> grind only
  have field (d : Nat) (ok : d+8 ≤ 240) (h : q ∈ (DataAccess.mk false (addr (a.peer+d)) 8).addresses) :
      contract.readable m a q := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have h8 : j < 8 := List.mem_range.mp hj
    have := he.peerFit
    apply Or.inl
    unfold Fits at this
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← hwrite];exact field 16 (by decide) hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (within_of_add he.slotFit (List.mem_range.mp hj))
  · rw [← hwrite];exact field 112 (by decide) hp
  · rw [← hwrite];exact field 104 (by decide) hp
  · rw [← hwrite];exact writeAccess he hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


private theorem lengthBound (e : Env) (m : Memory) (a : Args) : (trace e m a).length ≤ stepBound m a := by
  unfold trace
  cases path m a <;> simp [events,endLog,stepBound]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len := lengthBound e m a
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace,events]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := flagBound m a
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
    rw [stackExact hsp] <;> try exact Nat.le_refl _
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
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl


private theorem sameRoutes {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  simp only [trace,accesses,samePath he hm,events,memoryLog,endLog,exitData,hp.1,hp.2.2.2.2.2.1,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := sameRoutes he₁ hpub hm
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

abbrev ControlTrace : Prop := Lantern.Reference.NodePeerServes.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (sameRoutes he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes args.preset)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.peer)).set .rsi (addr args.slot)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes args.preset).size, fetchAt (imageBytes args.preset) (instrAt args.preset) base, bytesLoaded (imageBytes args.preset) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes args.preset) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes args.preset).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 240 p ∨ Within 0x22000 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes args.preset).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodePeerServes
