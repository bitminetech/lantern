import LanternProofs.X86_64.AppendPendingDeposit.Program

namespace Lantern.X86_64.AppendPendingDeposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000



structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

variable {k : Shape}

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem codeRetAddr (e : Env) (h : Image k e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image k e) (hl : bytesLoaded ((imageBytes k)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt k)) off = some i)
    (fits : off + i.len ≤ ((imageBytes k)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes k)) ((instrAt k)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; cases k <;> simp [bodyLen,cut,Shape.capped] at fits <;> omega)

abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine).returned e f ∧ ((spec).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes (shape a)) e.base mem := by
  have hcode : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by cases shape a <;> decide : (imageBytes (shape a)).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : (instrAt (shape a)) i = some op)
    (fits : i + op.len ≤ (bodyLen (shape a))) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,frame,?_,?_,?_⟩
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


theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : (instrAt (shape a)) i = some returnInstr) (bound : i+1 ≤ (bodyLen (shape a)))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : result m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp := by
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (gf g hr).trans (p.saved g (by simpa [sysvCalleeSaved] using hg))
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

theorem step_copyByte_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step copyByte s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, copyByte, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

theorem step_copyByte_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step copyByte s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, copyByte, hstop, z', Cpu.setRip]

theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne


end Lantern.X86_64.AppendPendingDeposit
