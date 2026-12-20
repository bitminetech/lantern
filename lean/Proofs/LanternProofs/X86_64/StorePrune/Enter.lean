import LanternProofs.X86_64.StorePrune.Frame

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}

set_option linter.unusedSimpArgs false
theorem stackFit (ha : Admitted e m a) (_lo : frame e ≤ p) (hi : p+n ≤ frame e+96) : Fits p n := by
  have := frameFit ha
  unfold Fits at *;omega

theorem stacked (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → stack e.env z := by
  intro z hz
  apply inFrame ha
  unfold Within at *;omega

theorem frameSafe (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → ¬code e.env z :=
  fun z hz => (ha.entry.stackApart z (stacked ha lo hi z hz)).1

abbrev slot (e : Setup) (j : Nat) := frame e+40+8*j

def savedWord (e : Setup) : Nat → BitVec 64
  | 0 => e.cpu.regs.get .r15
  | 1 => e.cpu.regs.get .r14
  | 2 => e.cpu.regs.get .r13
  | 3 => e.cpu.regs.get .r12
  | 4 => e.cpu.regs.get .rbp
  | 5 => e.cpu.regs.get .rbx
  | 6 => e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  | _ => 0

structure Snapshot (e : Setup) (m b : Lantern.Reference.Memory) (lo hi : Nat) : Prop where
  before : Before (stack e.env) m b
  word : ∀ j, lo ≤ j → j < hi → u64At b (slot e j) = (savedWord e j).toNat

variable {b₀ b₁ : Lantern.Reference.Memory} {lo hi : Nat}

theorem slotFit (ha : Admitted e m a) (lt : j < 7) : Fits (slot e j) 8 :=
  stackFit ha (by unfold slot;omega) (by unfold slot;omega)

theorem Snapshot.keep (ha : Admitted e m a) (snap : Snapshot e m b₀ lo hi)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (_lt : i < 7)
    (hj : lo ≤ j) (hj' : j < hi) (ne : i ≠ j) (bound : hi ≤ 7) :
    u64At b₁ (slot e j) = (savedWord e j).toNat := by
  have keep := w.kept (slotFit ha (j := j) (by omega)) (by unfold Apart slot;omega)
  exact (sameRead keep).trans (snap.word j hj hj')

theorem Snapshot.add (ha : Admitted e m a) (snap : Snapshot e m b₀ (i+1) 7)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (lt : i < 7) :
    Snapshot e m b₁ i 7 := by
  refine ⟨w.before snap.before (stacked ha (by unfold slot;omega) (by unfold slot;omega)),?_⟩
  intro j hj hj'
  by_cases same : i = j
  · subst j;exact w.value
  exact snap.keep ha w lt (by omega) (by omega) same (by omega)

def Secured (e : Setup) (s : Cpu) :=
  ∀ j, j < 7 → u64At s.mem.read (slot e j) = (savedWord e j).toNat

theorem returnTop (ha : Admitted e m a) :
    e.cpu.regs.get .rsp = addr (frame e+88) := by
  have sz := limits ha
  rw [show frame e+88 = (e.cpu.regs.get .rsp).toNat by unfold frame top at *;omega,addr,BitVec.ofNat_toNat];rfl

open BuilderPaymentQuorum (step_push_q step_pop_q)
theorem frameDepth (ha : Admitted e m a)
    (sp : s.regs.get .rsp = addr (frame e+j)) (le : j ≤ 88) : shallow e s := by
  unfold shallow
  rw [sp,returnTop ha,addr,addr,BitVec.ofNat_add,BitVec.ofNat_add]
  have eq : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  bv_omega

theorem push (ha : Admitted e m a) (h : Ready e i s)
    (g : GPR) (n : Nat) (op : instrAt e.pr i = some ⟨.push .q (.reg g),n⟩)
    (bd : i < 436 ∧ i+n ≤ 436)
    (lt : j < 6) (reg : s.regs.get g = savedWord e j)
    (sp : s.regs.get .rsp = addr (slot e (j+1)))
    (snap : Snapshot e m s.mem.read (j+1) 7) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i ⟨.push .q (.reg g),n⟩] [wr (slot e j) 8] ∧
      Snapshot e m t.mem.read j 7 ∧ t.regs.get .rsp = addr (slot e j) ∧
      ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  let t := step ⟨.push .q (.reg g),n⟩ s
  obtain ⟨live,mem,pc,flags,sp',regs⟩ := step_push_q s g n h.live
  have ptr : s.regs.get .rsp - 8#64 = addr (slot e j) := by
    rw [sp,show slot e (j+1) = slot e j+8 by unfold slot;omega,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [ptr] at sp' mem
  have ft := slotFit (j := j) ha (by omega)
  have w : Stored s.mem.read t.mem.read (slot e j) 8 (savedWord e j).toNat := by
    change t.mem = _ at mem
    rw [mem,reg]
    exact ⟨(readLE_writeN _ _ _ _ ft (by decide)).trans (Nat.mod_eq_of_lt (savedWord e j).isLt),
      writeN_read_outside_within _ _ _ _ ft⟩
  have safe := frameSafe (p := slot e j) (n := 8) ha (by unfold slot;omega) (by unfold slot;omega)
  refine ⟨t,⟨?_,live,?_,?_,fun z hz => (w.away _ (fun hw => safe _ hw hz)).trans (h.stable _ hz)⟩,
    single ha h _ op bd ⟨rfl,rfl⟩ rfl ?_,snap.add ha w (by omega),sp',regs⟩
  · rw [show t.rip = _ from pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [show t.flags = _ from flags];exact h.df
  · apply frameDepth (j := 40 + 8*j) ha _ (by omega)
    rw [← Nat.add_assoc];exact sp'
  · exact congrArg (fun x => [DataAccess.mk true x 8]) ptr

theorem entrySlot (ha : Admitted e m a) : Snapshot e m e.cpu.mem.read 6 7 := by
  refine ⟨fun p _ => ha.entry.memory p,?_⟩
  intro j lo hi
  have : j = 6 := by omega
  subst j
  have pc : e.cpu.regs.get .rsp = addr (slot e 6) := returnTop ha
  change _ = (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)).toNat
  rw [pc,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (slotFit ha (by decide)),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]


theorem spsub (h : s.ms = none)
    (stepEq : t = step ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩ s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp - 40 ∧
      ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  subst t
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact h | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem spadd (h : s.ms = none)
    (stepEq : t = step ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩ s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp + 40 ∧
      ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  subst t
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact h | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem allocate (ha : Admitted e m a) (h : Ready e 10 s) (sp : s.regs.get .rsp = addr (slot e 0)) :
    ∃ t, Ready e 14 t ∧ Segment e s t [entry e 10 i10] [] ∧ t.mem = s.mem ∧
      t.regs.get .rsp = addr (frame e) ∧ ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  generalize st : step i10 s = t
  obtain ⟨pc,live,df,mem,next,regs⟩ := spsub h.live st.symm
  have ptr : t.regs.get .rsp = addr (frame e) := by
    rw [next,sp,slot,Nat.mul_zero,Nat.add_zero,addr,addr,BitVec.ofNat_add];bv_omega
  refine ⟨t,⟨?_,live,df.trans h.df,frameDepth (j := 0) ha ptr (by decide),?_⟩,
    single ha h _ rfl (by decide) ⟨rfl,rfl⟩ st.symm rfl,mem,ptr,regs⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [mem];exact h.stable

def saveLog (e : Setup) : Log :=
  [entry e 0 i0,
    entry e 1 i1,
    entry e 2 i2,
    entry e 4 i4,
    entry e 6 i6,
    entry e 8 i8,
    entry e 10 i10]

def saveAccess (e : Setup) :=
  [wr (slot e 5) 8,
    wr (slot e 4) 8,
    wr (slot e 3) 8,
    wr (slot e 2) 8,
    wr (slot e 1) 8,
    wr (slot e 0) 8]

theorem saveFrame (ha : Admitted e m a) :
    ∃ t, Ready e 14 t ∧
      Segment e e.cpu t (saveLog e) (saveAccess e) ∧
      Snapshot e m t.mem.read 0 7 ∧ t.regs.get .rsp = addr (frame e) ∧
      ∀ k, k ≠ .rsp → t.regs.get k = e.cpu.regs.get k := by
  have h0 := Ready.initial ha
  have b0 := entrySlot ha
  have sp0 : e.cpu.regs.get .rsp = addr (slot e 6) := returnTop ha
  have keep0 (k : GPR) (_ : k ≠ .rsp) : e.cpu.regs.get k = e.cpu.regs.get k := rfl
  obtain ⟨s1,h1,l1,b1,sp1,r1⟩ :=
    push ha h0 .rbx 1 rfl (by decide) (j := 5) (by decide)
      (keep0 .rbx (by decide)) sp0 b0
  have keep1 (k : GPR) (ne : k ≠ .rsp) := (r1 k ne).trans (keep0 k ne)
  obtain ⟨s2,h2,l2,b2,sp2,r2⟩ :=
    push ha h1 .rbp 1 rfl (by decide) (j := 4) (by decide)
      (keep1 .rbp (by decide)) sp1 b1
  have keep2 (k : GPR) (ne : k ≠ .rsp) := (r2 k ne).trans (keep1 k ne)
  obtain ⟨s3,h3,l3,b3,sp3,r3⟩ :=
    push ha h2 .r12 2 rfl (by decide) (j := 3) (by decide)
      (keep2 .r12 (by decide)) sp2 b2
  have keep3 (k : GPR) (ne : k ≠ .rsp) := (r3 k ne).trans (keep2 k ne)
  obtain ⟨s4,h4,l4,b4,sp4,r4⟩ :=
    push ha h3 .r13 2 rfl (by decide) (j := 2) (by decide)
      (keep3 .r13 (by decide)) sp3 b3
  have keep4 (k : GPR) (ne : k ≠ .rsp) := (r4 k ne).trans (keep3 k ne)
  obtain ⟨s5,h5,l5,b5,sp5,r5⟩ :=
    push ha h4 .r14 2 rfl (by decide) (j := 1) (by decide)
      (keep4 .r14 (by decide)) sp4 b4
  have keep5 (k : GPR) (ne : k ≠ .rsp) := (r5 k ne).trans (keep4 k ne)
  obtain ⟨s6,h6,l6,b6,sp6,r6⟩ :=
    push ha h5 .r15 2 rfl (by decide) (j := 0) (by decide)
      (keep5 .r15 (by decide)) sp5 b5
  have keep6 (k : GPR) (ne : k ≠ .rsp) := (r6 k ne).trans (keep5 k ne)
  obtain ⟨s7,h7,l7,m7,sp7,r7⟩ := allocate ha h6 sp6
  have keep7 (k : GPR) (ne : k ≠ .rsp) := (r7 k ne).trans (keep6 k ne)
  have b7 : Snapshot e m s7.mem.read 0 7 := by rw [m7];exact b6
  exact ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),b7,sp7,keep7⟩

theorem rollback (ha : Admitted e m a) {after : Lantern.Reference.Memory}
    (h : Before (stack e.env) m after) : Unchanged m after a := by
  intro q hq
  apply h
  rcases hq with hs|hs
  · exact fun st => (ha.entry.stackApart q st).2.1 (.inl hs)
  · exact (ha.scratch q hs).1

end Lantern.Proofs.X86_64.StorePrune
