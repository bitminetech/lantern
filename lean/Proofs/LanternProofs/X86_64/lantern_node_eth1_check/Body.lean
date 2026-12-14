import LanternProofs.X86_64.lantern_node_eth1_check.Frame

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def loadIndex (p : Preset) : Instr := loadInst .rax (indexOffset p)

def setupInsts (p : Preset) : List Instr := [loadIndex p, openInst]

def checkEnd (p : Preset) (f : Fork) : Nat := 26 + span (checkInsts p f)
def bodyEnd (p : Preset) (f : Fork) : Nat := checkEnd p f + span resultInsts

theorem bodyImage (p : Preset) (f : Fork) :
    program p f = offsets 0 saves ++ offsets 14 (setupInsts p) ++
      offsets 26 (checkInsts p f) ++ offsets (checkEnd p f) resultInsts ++
      offsets (bodyEnd p f) restores := by
  cases p <;> cases f <;> decide

private theorem setupMember (p : Preset) (f : Fork) (x : Nat × Instr)
    (h : x ∈ offsets 14 (setupInsts p)) : x ∈ program p f := by
  rw [bodyImage]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem checkMember (p : Preset) (f : Fork) (x : Nat × Instr)
    (h : x ∈ offsets 26 (checkInsts p f)) : x ∈ program p f := by
  rw [bodyImage]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem writeMember (p : Preset) (f : Fork) (x : Nat × Instr)
    (h : x ∈ offsets (checkEnd p f) resultInsts) : x ∈ program p f := by
  rw [bodyImage]
  simp only [List.mem_append]
  exact Or.inl (Or.inr h)

theorem restoreMember (p : Preset) (f : Fork) (x : Nat × Instr)
    (h : x ∈ offsets (bodyEnd p f) restores) : x ∈ program p f := by
  rw [bodyImage]
  exact List.mem_append_right _ h

private theorem accessLoad (s : Cpu) (r : GPR) (off : Nat) :
    accessOf (loadInst r off) s = [⟨false, s.regs.get .rdi + addr off, 8⟩] := by
  simp [accessOf, loadInst, dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem accessCompare (s : Cpu) (p : Preset) :
    accessOf (compareInst p) s = [⟨false, s.regs.get .rdi + addr (requestsOffset p), 8⟩] := by
  simp [accessOf, compareInst, dataAccesses, operandAccess, Ea.addr, Ea.offset]

theorem accessStore (s : Cpu) (r : GPR) (n l : Nat) :
    accessOf (storeInst (.reg r) n l) s = [⟨true, s.regs.get .rsi + addr n, 8⟩] := by
  simp [accessOf, storeInst, dataAccesses, operandAccess, Ea.addr, Ea.offset]

def indexRead (a : Args) : DataAccess := ⟨false, addr (a.state + indexOffset a.preset), 8⟩

def checkReads (a : Args) : List DataAccess :=
  if compares a.fork then [⟨false, addr (a.state + requestsOffset a.preset), 8⟩] else []

def checkHeights (p : Preset) (f : Fork) : List Nat := (checkInsts p f).map fun _ => 96

structure BodyState (e : Env) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  kept : ∀ g : GPR, g ≠ .rax → g ≠ .rcx → s.regs.get g = (if g = .rsp then slot e 88 else e.cpu.regs.get g)
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df
  memory : s.mem = frameMemory e
  placed : bytesLoaded (image a.preset a.fork) e.base s.mem

theorem BodyState.stackReg {e : Env} {a : Args} {s : Cpu} (h : BodyState e a s) :
    s.regs.get .rsp = slot e 88 := by simpa using h.kept .rsp (by decide) (by decide)

theorem BodyState.argument {e : Env} {a : Args} {s : Cpu} (h : BodyState e a s) {g : GPR}
    (hr : g = .rdi ∨ g = .rsi) : s.regs.get g = e.cpu.regs.get g := by
  rcases hr with rfl | rfl
  · exact (h.kept .rdi (by decide) (by decide)).trans (ite_eq_right (by decide))
  · exact (h.kept .rsi (by decide) (by decide)).trans (ite_eq_right (by decide))

private theorem BodyState.put {e : Env} {a : Args} {s : Cpu} (h : BodyState e a s)
    (r : GPR) (hr : r = .rax ∨ r = .rcx) (val : Val) (len : Nat) : BodyState e a (put s r val len) := by
  refine ⟨h.live, ?_, h.fp, h.df, h.memory, h.placed⟩
  intro g hg hx
  rw [putRegOther _ _ _ _ _ (by rcases hr with rfl | rfl <;> assumption), h.kept g hg hx]

private theorem BodyState.clearCx {e : Env} {a : Args} {s : Cpu} (h : BodyState e a s) :
    BodyState e a (clear s .rcx) := by
  refine ⟨h.live, ?_, h.fp, h.df, h.memory, h.placed⟩
  intro g hg hx
  rw [clear, putRegOther _ _ _ _ _ hx]
  exact h.kept g hg hx

theorem BodyState.compare {e : Env} {a : Args} {s : Cpu} (h : BodyState e a s) (x y : Val) :
    BodyState e a (compare s x y) :=
  ⟨h.live, h.kept, h.fp, h.df, h.memory, h.placed⟩

theorem BodyState.read {e : Env} {m : Memory} {a : Args} {s : Cpu} (h : BodyState e a s)
    (he : Entry m a) (ha : admitted e m a) (off : Nat) (bounds : off + 8 ≤ a.stateBytes) :
    s.mem.readSize .q (addr (a.state + off)) = addr (u64At m (a.state + off)) :=
  stateRead ha he (fun q hq => by rw [h.memory, frameStoreOutside ha q hq]) off bounds

theorem setup {e : Env} {m : Memory} {a : Args} {s : Cpu} (he : Entry m a)
    (ha : admitted e m a) (h : Entered e a s) :
    ∃ t, Walk e s t 14 (setupInsts a.preset) [indexRead a] [96, 96] ∧
      BodyState e a t ∧ t.rip = e.base + addr 26 ∧
      t.regs.get .rax = addr (index m a) ∧ t.regs.get .rcx = 1 := by
  have initial : BodyState e a s := by
    refine ⟨h.live, ?_, h.fp, h.df, h.memory, h.placed⟩
    intro g _ _
    by_cases hg : g = .rsp
    · subst g; simpa using h.sp
    · simpa [hg] using h.original g hg
  let value := addr (index m a)
  let t1 := put s .rax value 7
  let t2 := put t1 .rcx 1 5
  have part : BodyState e a t1 := initial.put .rax (Or.inl rfl) value 7
  have dataIn : s.regs.get .rdi = addr a.state := (initial.argument (Or.inl rfl)).trans (argumentRegs ha).1
  have hb := Nat.le_trans (indexBound a.preset a.fork) he.fixedFits
  have step1 : X86.step (loadIndex a.preset) s = t1 := by
    rw [loadIndex, loadStep _ h.live, dataIn]
    change put s .rax (s.mem.readSize .q (BitVec.ofNat 64 a.state +
      BitVec.ofNat 64 (indexOffset a.preset))) 7 = _
    rw [← BitVec.ofNat_add, initial.read he ha _ hb]
    rfl
  have step2 : X86.step openInst t1 = t2 := openStep _ part.live
  have hp : t1.rip = e.base + addr 21 := by
    change s.rip + addr 7 = _
    rw [h.pc, BitVec.add_assoc]
    rfl
  have hq : t2.rip = e.base + addr 26 := by
    change t1.rip + addr 5 = _
    rw [hp, BitVec.add_assoc]
    rfl
  have f1 := fetchMember ha.1 h.placed h.pc (setupMember _ _ (14, loadIndex a.preset) (by simp [setupInsts, offsets]))
  have f2 := fetchMember ha.1 part.placed hp
    (setupMember _ _ (21, openInst) (by simp [setupInsts, offsets, loadIndex, loadInst]))
  have ac : accessOf (loadIndex a.preset) s = [indexRead a] := by
    rw [loadIndex, accessLoad, dataIn, indexRead]
    simp only [addr, BitVec.ofNat_add]
  have h1 : (sp e + 8 - s.regs.get .rsp).toNat = 96 := by
    rw [h.sp]
    exact stackHeight e 88 (by decide)
  have h2 : (sp e + 8 - t1.regs.get .rsp).toNat = 96 := by
    rw [part.stackReg]
    exact stackHeight e 88 (by decide)
  have w2 := WalkStep hp f2 part.live step2 (show accessOf openInst t1 = [] from rfl) h2
  have w1 := Walk.cons h.pc f1 h.live step1 ac h1 w2
  refine ⟨t2, w1, part.put .rcx (Or.inr rfl) 1 5, hq, ?_, putRegSame _ _ _ _⟩
  exact (putRegOther _ _ _ _ _ (by decide)).trans (putRegSame _ _ _ _)

theorem selectFlag {e : Env} {m : Memory} {a : Args} {s : Cpu} (he : Entry m a)
    (ha : admitted e m a) (h : BodyState e a s) (hp : s.rip = e.base + addr 26)
    (rax : s.regs.get .rax = addr (index m a)) (rcx : s.regs.get .rcx = 1) :
    ∃ t, Walk e s t 26 (checkInsts a.preset a.fork) (checkReads a) (checkHeights a.preset a.fork) ∧
      BodyState e a t ∧ t.rip = e.base + addr (checkEnd a.preset a.fork) ∧
      t.regs.get .rax = addr (index m a) ∧ t.regs.get .rcx = addr (bridge m a) := by
  have ht : (sp e + 8 - s.regs.get .rsp).toNat = 96 := by
    rw [h.stackReg]
    exact stackHeight e 88 (by decide)
  cases c : compares a.fork with
  | false =>
    cases d : deprecated a.fork with
    | false =>
      simp only [checkInsts, checkReads, checkHeights, checkEnd, c, d, Bool.false_eq_true,
        ite_false, List.map_nil, span, List.sum_nil, Nat.add_zero]
      exact ⟨s, Walk.empty e s 26, h, hp, rax, by simpa [bridge, bridgeFlag, c, d] using rcx⟩
    | true =>
      let t := clear s .rcx
      have hf := fetchMember ha.1 h.placed hp (checkMember _ _ (26, zeroCx)
        (by simp [checkInsts, c, d, offsets]))
      have step := clearCxStep s h.live
      have w := WalkStep hp hf h.live step (show accessOf zeroCx s = [] by rfl) ht
      refine ⟨t, ?_, h.clearCx, ?_, ?_, ?_⟩
      · simpa [checkInsts, checkReads, checkHeights, c, d] using w
      · simp only [checkEnd, checkInsts, c, d, Bool.false_eq_true, ite_false, ite_true]
        change s.rip + addr 2 = e.base + addr 28
        rw [hp, BitVec.add_assoc]
        rfl
      · exact (putRegOther _ _ _ _ _ (by decide)).trans rax
      · change (put _ .rcx 0 2).regs.get .rcx = _
        rw [putRegSame]
        simp [bridge, bridgeFlag, d, addr]
  | true =>
    have d : deprecated a.fork = false := by
      have ef : a.fork = .electra := by simpa only [compares_eq, beq_iff_eq] using c
      rw [ef]
      decide
    let start := addr (requestsStart m a)
    let deposit := addr (index m a)
    let t1 := clear s .rcx
    let t2 := compare t1 deposit start
    let t3 := choose t2 (!decide (deposit = start))
    have h1 : BodyState e a t1 := h.clearCx
    have h2 : BodyState e a t2 := h1.compare _ _
    have h3 : BodyState e a t3 := h2.put .rcx (Or.inr rfl) _ _
    have step1 : X86.step zeroCx s = t1 := clearCxStep s h.live
    have regState : t1.regs.get .rdi = addr a.state := (h1.argument (Or.inl rfl)).trans (argumentRegs ha).1
    have hb := Nat.le_trans (requestsBound a.preset a.fork c) he.fixedFits
    have rax1 : t1.regs.get .rax = deposit := (putRegOther _ _ _ _ _ (by decide)).trans rax
    have step2 : X86.step (compareInst a.preset) t1 = t2 := by
      rw [compareStep _ _ h1.live, rax1, regState]
      change compare t1 deposit (t1.mem.readSize .q
        (BitVec.ofNat 64 a.state + BitVec.ofNat 64 (requestsOffset a.preset))) = _
      rw [← BitVec.ofNat_add, h1.read he ha _ hb]
      rfl
    have step3 : X86.step nonzeroInst t2 = t3 := by
      have hc : t2.regs.get .rcx = 0 := putRegSame _ .rcx 0 2
      rw [nonzeroStep _ h2.live hc]
      change choose t2 (!(compare t1 deposit start).flags.zf) = _
      rw [compareZF]
    have hp1 : t1.rip = e.base + addr 28 := by
      change s.rip + addr 2 = _
      rw [hp, BitVec.add_assoc]
      rfl
    have hp2 : t2.rip = e.base + addr 35 := by
      change t1.rip + addr 7 = _
      rw [hp1, BitVec.add_assoc]
      rfl
    have hp3 : t3.rip = e.base + addr 38 := by
      change t2.rip + addr 3 = _
      rw [hp2, BitVec.add_assoc]
      rfl
    have f1 := fetchMember ha.1 h.placed hp (checkMember _ _ (26, zeroCx)
      (by simp [checkInsts, c, offsets]))
    have f2 := fetchMember ha.1 h1.placed hp1 (checkMember _ _ (28, compareInst a.preset)
      (by simp [checkInsts, c, offsets, zeroCx]))
    have f3 := fetchMember ha.1 h2.placed hp2 (checkMember _ _ (35, nonzeroInst)
      (by simp [checkInsts, c, offsets, zeroCx, compareInst]))
    have ac2 : accessOf (compareInst a.preset) t1 = checkReads a := by
      rw [accessCompare, regState]
      simp [checkReads, c, addr, BitVec.ofNat_add]
    have ht1 : (sp e + 8 - t1.regs.get .rsp).toNat = 96 := by
      rw [h1.stackReg]
      exact stackHeight e 88 (by decide)
    have ht2 : (sp e + 8 - t2.regs.get .rsp).toNat = 96 := by
      rw [h2.stackReg]
      exact stackHeight e 88 (by decide)
    have w3 := WalkStep hp2 f3 h2.live step3 (show accessOf nonzeroInst t2 = [] by rfl) ht2
    have w2 := Walk.cons hp1 f2 h1.live step2 ac2 ht1 w3
    have w1 := Walk.cons hp f1 h.live step1 (show accessOf zeroCx s = [] by rfl) ht w2
    refine ⟨t3, ?_, h3, ?_, ?_, ?_⟩
    · simpa [checkInsts, c, checkHeights] using w1
    · simpa [checkEnd, checkInsts, c, span, zeroCx, compareInst, nonzeroInst] using hp3
    · exact (putRegOther _ _ _ _ _ (by decide)).trans rax1
    · have eq : deposit = start ↔ index m a = requestsStart m a := by
        constructor
        · intro hn
          have hn' := congrArg BitVec.toNat hn
          simpa only [deposit, start, addr, index, requestsStart, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (u64At_lt m (a.state + indexOffset a.preset)),
            Nat.mod_eq_of_lt (u64At_lt m (a.state + requestsOffset a.preset))] using hn'
        · exact congrArg addr
      change (put t2 .rcx _ 3).regs.get .rcx = _
      rw [putRegSame, bridge, bridgeFlag]
      by_cases hEq : deposit = start
      · simp [c, d, hEq, eq.mp hEq]
      · have hn : index m a ≠ requestsStart m a := fun same => hEq (eq.mpr same)
        simp [c, d, hEq, hn, addr]

end Lantern.Proofs.X86_64.lantern_node_eth1_check
