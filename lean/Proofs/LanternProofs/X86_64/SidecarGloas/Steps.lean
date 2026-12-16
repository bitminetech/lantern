import LanternProofs.X86_64.SidecarGloas.Program


namespace Lantern.X86_64.SidecarGloas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192


abbrev jump (cc : Cc) (delta : Val) : Instr := ⟨.jcc cc delta, 2⟩
theorem codeRetAddr (e : Env) {p : Preset} (h : Image p e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

def before (e : Env) (a : Args) (v : Nat) :=
  if v = 0 then e.cpu.mem else e.cpu.mem.writeSize .q (addr a.out) 0

def output (e : Env) (a : Args) (v : Nat) := (before e a v).writeSize .q (addr a.out) (addr v)
def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide)

theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=

  by
    unfold output before
    rw [writeSize_q_unchanged _ _ _ he.outFit q hq]
    split
    · rfl
    · exact writeSize_q_unchanged _ _ _ he.outFit q hq
theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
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

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 51) (ht : t = step op s)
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


theorem done {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (v i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 51)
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
    exact (gf g hr.1).trans (p.regs g hr.2.1)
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

theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx => g x hx) df (zeroFP h.live),v⟩

theorem branch {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : At e s i (output e a 0)) (cc : Cc) (delta : Val)
    (ht : t = step (jump cc delta) s)
    (target : Nat) (ok : target < 51) (offset : addr (i+2) + delta = addr target)
    (P : Prop) [Decidable P] (flag : cc.eval s.flags = decide P) :
    At e t (if P then target else i+2) (output e a 0) ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + delta = e.base + addr target := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [dest]; exact ((h.memory.symm ▸ afterStore he ha 0 : bytesLoaded (imageBytes a.preset) e.base s.mem).2 ⟨target,by rw [bodySize];exact ok⟩).1
  rw [ht,jump,step_jcc cc delta h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  split <;> rfl

theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step op0 s =
      (s.writeMem .q (s.regs.get .rdx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, op0, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

theorem setStep {s : Cpu} (h : s.ms = none) :
    X86.step op10 s =
      (s.writeMem .q (s.regs.get .rdx) 1).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, op10, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

theorem op1Step {s : Cpu} (h : s.ms = none) :
    step op1 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi+8)) 128 s.flags)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,op1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem op6Step {s : Cpu} (h : s.ms = none) :
    step op6 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi+208)) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,op6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem op8Step {s : Cpu} (h : s.ms = none) :
    step op8 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi+40)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,op8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem op3Step {s : Cpu} (h : s.ms = none) :
    step op3 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi+24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,op3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem statusStep {s : Cpu} (h : s.ms = none) :
    step op4 s = {s with
      flags := Flags.logic .q (s.regs.get .rax &&& s.regs.get .rax)
        (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}
      rip := s.rip + 3} := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,op4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    getReg_q,Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Cpu.undefBit,Cpu.setRip,Cpu.setFlags]
  rfl

theorem bitFlag (s : Cpu) (x : Val) :
    Cc.eval .e (Flags.logic .q (x &&& x) (s.oracle.bits s.oracle.cursor) s.flags) =
      decide (x &&& x = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,beq_iff_eq]


theorem flagBelow (v : Nat) (hv : v < 2^64) (f : Flags) :
    Cc.eval .ae (Flags.sub .q (addr v) 128 f) = decide (¬v < 128) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
  apply Bool.eq_iff_iff.mpr
  simp

theorem flagNe (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .ne (Flags.sub .q (addr x) (addr y) f) = decide (¬x = y) := by
  have eq : addr x = addr y ↔ x = y := by
    constructor
    · intro h
      have hh := congrArg BitVec.toNat h
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using hh
    · intro h; rw [h]
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,beq_iff_eq]
  change ¬(Flags.subResult .q (addr x) (addr y) = 0#64) ↔ _
  rw [← eq]
  have sub : ∀ x y : Val, Flags.subResult .q x y = x-y := by
    intro x y
    simp [Flags.subResult,uval_q]
  rw [sub]
  bv_omega

theorem field {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) {s : Cpu} {i : Nat} (h : At e s i (output e a 0))
    (p n d : Nat) (fit : Fits p n) (apart : Apart a.out 8 p n) (ok : d+8 ≤ n) :
    s.mem.readSize .q (addr p + addr d) = addr (u64At m (p+d)) := by
  rw [h.memory,← BitVec.ofNat_add]
  have ft : Fits (p+d) 8 := by unfold Fits at *; omega
  refine Eq.trans ?_ (readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory ft)
  unfold Mem.readSize
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  apply unchanged he
  unfold Within
  unfold Fits at ft
  unfold Apart at apart
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

end Lantern.X86_64.SidecarGloas
