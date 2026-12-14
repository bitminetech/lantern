import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternModels.X86_64.lantern_app_line_startImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternReference.AppLineStart

namespace Lantern.X86_64.lantern_app_line_start

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_app_line_start
open Lantern.Reference Lantern.Reference.AppLineStart Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 4

private abbrev prefixInst : Instr := Lantern.Proofs.X86_64.lantern_api_pending_kind.imm 30
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rdi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, prefixInst, [0xb8, 0x1e, 0, 0, 0]), (5, storeRoom, [0x48, 0x89, 0x07]),
   (8, zeroStatus, [0x31, 0xc0]), (10, returnInstr, [0xc3])]

theorem encodingMatches : program.flatMap (·.2.2) = bytes0.data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : bytes0.size = 11 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt bytes0 instrAt e.base
  loaded : e.loaded = bytesLoaded bytes0 e.base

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
  regs : ∀ g, g ≠ .rax → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg => (regs g hg).trans (h.regs g hg),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rdi) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, storeRoom, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

def trace (e : Env) : List (Val × Instr) := program.map fun x => (e.base + addr x.1, x.2.1)

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem traceCloses (e : Env) : closes 0 (trace e) = true := rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded bytes0 e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : instrAt off = some i)
    (fits : off + i.len ≤ bytes0.size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded bytes0 instrAt e.base s off i hl pc hi fits (by have := bodySize; omega)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ f, Run e.fetch e.cpu (trace e) f ∧ closes 0 (trace e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ machine.returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬spec.writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨hi, hadm⟩ := ha
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded bytes0 e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have outArg : e.cpu.regs.get .rdi = addr a.out := hadm.argValues 0 (by simp [argsList])
  let postMem := e.cpu.mem.writeSize .q (addr a.out) 30
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = X86.step prefixInst e.cpu := ⟨_, rfl⟩
  have hstep1 := Lantern.Proofs.X86_64.lantern_api_pending_kind.immStep e.cpu 30 init.live
  have v1 : s1.regs.get .rax = 30 := by rw [h1, hstep1]; rfl
  have p1 : At e s1 5 e.cpu.mem := by
    rw [h1, hstep1]
    refine ⟨init.live, ?_, rfl, ?_, init.direction, rfl⟩
    · change e.cpu.rip + addr 5 = _
      rw [init.pc, BitVec.add_assoc]; rfl
    · intro g hg
      cases g <;> first | rfl | exact (hg rfl).elim
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = X86.step storeRoom s1 := ⟨_, rfl⟩
  have hstep2 := storeStep p1.live
  have p2 : At e s2 8 postMem := by
    rw [h2, hstep2]
    refine ⟨p1.live, ?_, ?_, p1.regs, p1.direction, p1.fp⟩
    · change s1.rip + 3#64 = e.base + 8#64
      rw [p1.pc, BitVec.add_assoc]; rfl
    · change s1.mem.writeSize .q _ _ = _
      rw [p1.memory, p1.regs .rdi (by decide), outArg, v1]
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = X86.step zeroStatus s2 := ⟨_, rfl⟩
  have hstep3 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s2 p2.live
  rw [← show s3 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s2 from h3] at hstep3
  obtain ⟨l3, m3, pc3, df3, v3, g3⟩ := hstep3
  have p3 : At e s3 10 postMem := p2.same l3 pc3 m3 g3 df3 (h3.symm ▸ zeroFP p2.live)
  have hOut : ∀ q, ¬Within a.out 8 q → postMem.read q = e.cpu.mem.read q := by
    exact fun q hq => writeSize_q_unchanged _ _ _ he.outFits q hq
  have hpost : bytesLoaded bytes0 e.base postMem := by
    refine ⟨hcode.1, fun j => ⟨(hcode.2 j).1, ?_⟩⟩
    have inCode : code e (e.base + addr j.val) := by
      unfold code
      rw [hi.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < bytes0.size := j.isLt; have := bodySize; omega)]
      exact j.isLt
    rw [hOut _ (fun hw => hadm.dataApart _ hw inCode)]
    exact (hcode.2 j).2
  have hreturnMem : s3.mem.readSize .q (s3.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p3.memory, p3.regs .rsp (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h7⟩ : ∃ f, f = X86.step returnInstr s3 := ⟨_, rfl⟩
  have hstep7 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s3 p3.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s3 from h7] at hstep7
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep7
  have mf' : f.mem = postMem := mf.trans p3.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v3]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p3.direction⟩
    · rw [spf, p3.regs .rsp (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p3.regs g hr.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, prefixInst), (e.base + addr 5, storeRoom),
       (e.base + addr 8, zeroStatus), (e.base + addr 10, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← p3.pc]
    refine .step init.live (encodedFetch hi hcode init.pc rfl (by decide)) ?_
    rw [← h1]
    refine .step p1.live (encodedFetch hi (p1.memory ▸ hcode) p1.pc rfl (by decide)) ?_
    rw [← h2]
    refine .step p2.live (encodedFetch hi (p2.memory ▸ hpost) p2.pc rfl (by decide)) ?_
    rw [← h3, h7]
    exact .step p3.live (encodedFetch hi (p3.memory ▸ hpost) p3.pc rfl (by decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(e.cpu, prefixInst), (s1, storeRoom), (s2, zeroStatus), (s3, returnInstr)] := by
    change observe e.cpu [prefixInst, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h7.symm ▸ returnFP p3.live hcan).trans p3.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨haltStatus, ?_⟩
    rw [length_prefix, mf']
    exact ⟨by decide, readLE_write8 e.cpu.mem a.out 30 he.outFits⟩
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, prefixInst, Lantern.Proofs.X86_64.lantern_api_pending_kind.imm, storeRoom, zeroStatus,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset,
      p1.regs .rdi (by decide), outArg, p3.regs .rsp (by decide)]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h
    all_goals cases h
    · rfl
    · exact p1.regs _ (by decide)
    · exact p2.regs _ (by decide)
    · exact p3.regs _ (by decide)

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  simp only [accesses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with rfl | rfl
  · rw [← hwrite]; exact writeAccess he hp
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

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, hs, habi, hres, hframe, hacc, hc, hsp⟩ := execution e m a he ha
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hs).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, program, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl _ }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, rfl⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := AppLineStart.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x30000⟩
  let mem : Mem := mkCodeMem base bytes0
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (Regs.set default .rdi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, bytes0.size, fetchAt bytes0 instrAt base, bytesLoaded bytes0 base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := ⟨by decide, by unfold Fits; decide⟩
  have hload : bytesLoaded bytes0 base mem := by
    refine ⟨by decide, ?_⟩
    decide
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
      subst i; decide
    · intro i hi
      have h : i = 0 := by change i < 1 at hi; omega
      subst i; rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < bytes0.size)
        rw [bodySize]; bv_omega
      · exact fun h => h
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < bytes0.size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_app_line_start
