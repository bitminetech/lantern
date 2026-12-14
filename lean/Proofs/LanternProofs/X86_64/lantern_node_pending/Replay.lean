import LanternProofs.X86_64.lantern_node_pending.Body

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def descriptorReads (a : Args) (k : Kind) : List DataAccess :=
  if k = .builderPayments then [] else
    [⟨false, addr (a.state + field a.preset a.fork k), 8⟩,
      ⟨false, addr (a.state + field a.preset a.fork k + 8), 8⟩]

def writes (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩, ⟨true, addr (a.out + 16), 8⟩]

def bodyOps (a : Args) (k : Kind) : List Encoded :=
  caseEntries a.preset a.fork k ++
    (if k = .builderPayments then [] else descEntries a.fork) ++ storeEntries a.fork

def path (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  locate e (prefixOps m a ++ (match selected m a with
    | none => absentEntries a.fork
    | some k => bodyOps a k))

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  kindReads a ++ (match selected m a with
    | none => []
    | some k => descriptorReads a k ++ writes a) ++ [returnRead e]

def noJump (f : Fork) (k : Kind) : Prop :=
  k = .builderWithdrawals ∨ (k = .consolidations ∧ f ≠ .gloas)

instance (f : Fork) (k : Kind) : Decidable (noJump f k) := by unfold noJump; infer_instance

theorem absentAt (p : Preset) (f : Fork) :
    admittedInstr p f (absentOffset f) (move .rax noStateAnswer) ∧
      admittedInstr p f (absentOffset f + 5) retInst := by
  cases p <;> cases f <;> decide

theorem fieldAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    admittedInstr p f (caseOffset f k) (move .rax (field p f k)) ∧ field p f k < 2 ^ 32 := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem strideAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true)
    (separate : k ≠ .builderPayments) :
    admittedInstr p f (caseOffset f k + 5) (move .rsi (stride k)) := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem strideFits (k : Kind) : stride k < 2 ^ 32 := by cases k <;> decide

theorem fallsToDesc (f : Fork) (k : Kind) (h : available f k = true) (hf : noJump f k) :
    caseOffset f k + 5 + 5 = descriptorOffset f := by
  cases f <;> cases k <;> (first | contradiction | decide | simp [noJump] at hf)

theorem jumpsToDesc (p : Preset) (f : Fork) (k : Kind) (h : available f k = true)
    (hne : k ≠ .builderPayments) (hj : ¬noJump f k) :
    let src := caseOffset f k + 5 + 5
    let dst := descriptorOffset f
    admittedInstr p f src (jump src dst) ∧ src + 2 ≤ dst ∧ dst < (image p f).size := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide | simp [noJump] at hj)

theorem paymentAt (p : Preset) (f : Fork) (h : available f .builderPayments = true) :
    let start := caseOffset f .builderPayments
    let src := start + 5 + 5 + 5
    let dst := storeOffset f
    admittedInstr p f (start + 5) (move .rcx (paymentCount p)) ∧ paymentCount p < 2 ^ 32 ∧
    admittedInstr p f (start + 5 + 5) (move .rsi (stride .builderPayments)) ∧
    admittedInstr p f src (jump src dst) ∧ src + 2 ≤ dst ∧ dst < (image p f).size := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem descAt (p : Preset) (f : Fork) (h : active f = true) :
    admittedInstr p f (descriptorOffset f) readOffset ∧
    admittedInstr p f (descriptorOffset f + 4) readCount ∧
    admittedInstr p f (descriptorOffset f + 4 + 5) copyOffset := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem storesAt (p : Preset) (f : Fork) (h : active f = true) :
    let off := storeOffset f
    admittedInstr p f off (store .rax 0 3) ∧
    admittedInstr p f (off + 3) (store .rcx 8 4) ∧
    admittedInstr p f (off + 3 + 4) (store .rsi 16 4) ∧
    admittedInstr p f (off + 3 + 4 + 4) okInst ∧
    admittedInstr p f (off + 3 + 4 + 4 + 2) retInst := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem activeOfAvailable (f : Fork) (k : Kind) (h : available f k = true) :
    active f = true := by cases f <;> cases k <;> (first | contradiction | decide)

structure Values (e : Env) (m : Memory) (a : Args) (k : Kind)
    (tr : List (Val × Instr)) (acs : List DataAccess) where
  point : Point e a (storeOffset a.fork) tr acs
  offset : point.state.regs.get .rax = addr (viewOffset m a k)
  count : point.state.regs.get .rcx = addr (viewCount m a k)
  strideReg : point.state.regs.get .rsi = addr (stride k)
  memory : point.state.mem = e.cpu.mem

def paymentValues (ha : admitted e m a) (h : available a.fork .builderPayments = true)
    (p : Point e a (caseOffset a.fork .builderPayments) tr acs) (hm : p.state.mem = e.cpu.mem) :
    Values e m a .builderPayments
      (tr ++ locate e (caseEntries a.preset a.fork .builderPayments))
      (acs ++ descriptorReads a .builderPayments) := by
  let k : Kind := .builderPayments
  obtain ⟨fAt, fFit⟩ := fieldAt a.preset a.fork k h
  obtain ⟨cAt, cFit, sAt, jAt, jle, jlt⟩ := paymentAt a.preset a.fork h
  let f := immPoint ha.1 p .rax (field a.preset a.fork k) (Or.inl rfl) fFit fAt
  let c := immPoint ha.1 f .rcx (paymentCount a.preset) (Or.inr (Or.inl rfl)) cFit cAt
  let s := immPoint ha.1 c .rsi (stride k) (Or.inr (Or.inr (Or.inl rfl))) (strideFits k) sAt
  let j := jumpPoint ha.1 s jAt jle jlt
  have off : j.state.regs.get .rax = addr (viewOffset m a k) := by
    change (put (put f.state .rcx _ 5) .rsi _ 5).regs.get .rax = _
    rw [putOther _ _ _ _ _ (by decide), putOther _ _ _ _ _ (by decide)]
    exact putSame p.state .rax _ 5
  have cnt : j.state.regs.get .rcx = addr (viewCount m a k) := by
    change (put c.state .rsi _ 5).regs.get .rcx = _
    rw [putOther _ _ _ _ _ (by decide)]
    exact putSame f.state .rcx _ 5
  have str : j.state.regs.get .rsi = addr (stride k) := putSame c.state .rsi _ 5
  refine ⟨j.reindex rfl ?_ (by simp [descriptorReads]), off, cnt, str, hm⟩
  simp [locate, caseEntries, moveEntry, jumpEntry, k, List.append_assoc]

structure Descriptor (e : Env) (m : Memory) (a : Args) (k : Kind) (tr : List (Val × Instr))
    (acs : List DataAccess) where
  point : Point e a (descriptorOffset a.fork) tr acs
  fieldReg : point.state.regs.get .rax = addr (field a.preset a.fork k)
  strideReg : point.state.regs.get .rsi = addr (stride k)
  memory : point.state.mem = e.cpu.mem

def reachDescriptor (ha : admitted e m a) (h : available a.fork k = true)
    (hne : k ≠ .builderPayments) (p : Point e a (caseOffset a.fork k) tr acs)
    (hm : p.state.mem = e.cpu.mem) :
    Descriptor e m a k (tr ++ locate e (caseEntries a.preset a.fork k)) acs := by
  obtain ⟨fAt, fFit⟩ := fieldAt a.preset a.fork k h
  let f := immPoint ha.1 p .rax (field a.preset a.fork k) (Or.inl rfl) fFit fAt
  let s := immPoint ha.1 f .rsi (stride k) (Or.inr (Or.inr (Or.inl rfl))) (strideFits k)
    (strideAt a.preset a.fork k h hne)
  have off : s.state.regs.get .rax = addr (field a.preset a.fork k) := by
    change (put f.state .rsi _ 5).regs.get .rax = _
    rw [putOther _ _ _ _ _ (by decide)]
    exact putSame p.state .rax _ 5
  have str : s.state.regs.get .rsi = addr (stride k) := putSame f.state .rsi _ 5
  by_cases hj : noJump a.fork k
  · refine ⟨s.reindex (fallsToDesc _ _ h hj) ?_ rfl, off, str, hm⟩
    simp [locate, caseEntries, moveEntry, hne, show k = .builderWithdrawals ∨ (k = .consolidations ∧ a.fork ≠ .gloas) from hj, List.append_assoc]
  · obtain ⟨jAt, le, lt⟩ := jumpsToDesc a.preset a.fork k h hne hj
    let j := jumpPoint ha.1 s jAt le lt
    refine ⟨j.reindex rfl ?_ rfl, off, str, hm⟩
    simp [locate, caseEntries, moveEntry, jumpEntry, hne, show ¬ (k = .builderWithdrawals ∨ (k = .consolidations ∧ a.fork ≠ .gloas)) from hj, List.append_assoc]

def readDescriptor (ha : admitted e m a) (he : Entry m a) (h : available a.fork k = true)
    (hne : k ≠ .builderPayments) (p : Descriptor e m a k tr acs) :
    Values e m a k (tr ++ locate e (descEntries a.fork)) (acs ++ descriptorReads a k) := by
  obtain ⟨oAt, cAt, cpAt⟩ := descAt a.preset a.fork (activeOfAvailable _ _ h)
  let fo := a.state + field a.preset a.fork k
  have adr : p.point.state.regs.get .rdi + p.point.state.regs.get .rax = addr fo := by
    rw [p.point.frame.stateArg, stateReg ha, p.fieldReg, ← BitVec.ofNat_add]
  have ro : p.point.state.mem.readSize .q (addr fo) = addr (viewOffset m a k) := by
    simp only [p.memory, viewOffset, hne, ite_false]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (descriptorWordFits he h hne (by decide : 0 ≤ 8))
  have stepO := readOffsetStep p.point.state p.point.frame.live
  rw [adr, ro] at stepO
  have accessO : accessOf readOffset p.point.state = [⟨false, addr fo, 8⟩] := by
    simpa [accessOf, readOffset, dataAccesses, operandAccess, Ea.addr, Ea.offset, Scale.toVal] using adr
  let o := putPoint ha.1 p.point readOffset oAt .r8 _ (Or.inr (Or.inr (Or.inr rfl))) stepO accessO
  have adrC : o.state.regs.get .rdi + o.state.regs.get .rax + 8 = addr (fo + 8) := by
    change (put p.point.state .r8 _ 4).regs.get .rdi + (put p.point.state .r8 _ 4).regs.get .rax + 8 = _
    rw [putOther _ _ _ _ _ (by decide), putOther _ _ _ _ _ (by decide), adr, ← show addr 8 = (8 : Val) by rfl, ← BitVec.ofNat_add]
  have rc : o.state.mem.readSize .q (addr (fo + 8)) = addr (viewCount m a k) := by
    change p.point.state.mem.readSize .q _ = _
    simp only [p.memory, viewCount, hne, ite_false]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (descriptorWordFits he h hne (by decide : 8 ≤ 8))
  have stepC := readCountStep o.state o.frame.live
  rw [adrC, rc] at stepC
  have accessC : accessOf readCount o.state = [⟨false, addr (fo + 8), 8⟩] := by
    simpa [accessOf, readCount, dataAccesses, operandAccess, Ea.addr, Ea.offset, Scale.toVal] using adrC
  let c := putPoint ha.1 o readCount cAt .rcx _ (Or.inr (Or.inl rfl)) stepC accessC
  have regO : c.state.regs.get .r8 = addr (viewOffset m a k) := by
    change (put o.state .rcx _ 5).regs.get .r8 = _
    rw [putOther _ _ _ _ _ (by decide)]
    exact putSame p.point.state .r8 _ 4
  have stepCp := copyStep c.state c.frame.live
  rw [regO] at stepCp
  let cp := putPoint ha.1 c copyOffset cpAt .rax _ (Or.inl rfl) stepCp
    (show accessOf copyOffset c.state = [] from rfl)
  have count : cp.state.regs.get .rcx = addr (viewCount m a k) := by
    change (put c.state .rax _ 3).regs.get .rcx = _
    rw [putOther _ _ _ _ _ (by decide)]
    exact putSame o.state .rcx _ 5
  have stride' : cp.state.regs.get .rsi = addr (stride k) := by
    change (put (put (put p.point.state .r8 _ 4) .rcx _ 5) .rax _ 3).regs.get .rsi = _
    rw [putOther _ _ _ _ _ (by decide), putOther _ _ _ _ _ (by decide),
      putOther _ _ _ _ _ (by decide), p.strideReg]
  refine ⟨cp.reindex rfl ?_ ?_, putSame c.state .rax _ 3, count, stride', p.memory⟩
  · simp [locate, descEntries, List.append_assoc, readOffset, readCount]
  · simp [descriptorReads, hne, fo, List.append_assoc]

end Lantern.Proofs.X86_64.lantern_node_pending
