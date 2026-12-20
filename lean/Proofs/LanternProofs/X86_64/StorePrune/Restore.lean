import LanternProofs.X86_64.StorePrune.Enter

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

inductive Exit where
  | success
  | unknown
  | short

abbrev restorePC (path : Exit) (k : Nat) :=
  (match path with | .success => 381 | .unknown => 401 | .short => 421) + k

theorem pop (ha : Admitted e m a) (h : Ready e i s)
    (g : GPR) (n : Nat) (op : instrAt e.pr i = some ⟨.pop .q (.reg g),n⟩)
    (bd : i < 436 ∧ i+n ≤ 436) (ng : GPR.rsp ≠ g)
    (lt : j < 6) (sp : s.regs.get .rsp = addr (slot e j)) (sec : Secured e s) :
    ∃ t, Ready e (i+n) t ∧ Segment e s t [entry e i ⟨.pop .q (.reg g),n⟩] [rd (slot e j) 8] ∧
      t.mem = s.mem ∧ t.regs.get .rsp = addr (slot e (j+1)) ∧ t.regs.get g = savedWord e j ∧
      ∀ k, k ≠ .rsp → k ≠ g → t.regs.get k = s.regs.get k := by
  let t := step ⟨.pop .q (.reg g),n⟩ s
  obtain ⟨live,mem,pc,flags,sp',val,regs⟩ := BuilderPaymentQuorum.step_pop_q s g n h.live ng
  have ptr : t.regs.get .rsp = addr (slot e (j+1)) := by
    rw [show t.regs.get .rsp = _ from sp',sp,show slot e (j+1) = slot e j+8 by unfold slot;omega]
    exact (BitVec.ofNat_add ..).symm
  change t.mem = _ at mem
  have ft := slotFit (j := j) ha (by omega)
  refine ⟨t,⟨?_,live,?_,?_,?_⟩,single ha h _ op bd ⟨rfl,rfl⟩ rfl ?_,mem,ptr,?_,regs⟩
  · rw [show t.rip = _ from pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [show t.flags = _ from flags];exact h.df
  · apply frameDepth (j := 40 + 8*(j+1)) ha _ (by omega)
    rw [← Nat.add_assoc];exact ptr
  · rw [mem];exact h.stable
  · exact congrArg (fun x => [DataAccess.mk false x 8]) sp
  · rw [show t.regs.get g = _ from val,sp,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ft,
      sec j (by omega),BitVec.ofNat_toNat];rfl

theorem releaseFrame (ha : Admitted e m a) (h : Ready e i s) (sp : s.regs.get .rsp = addr (frame e))
    (op : instrAt e.pr i = some i381)
    (bd : i < 436 ∧ i+4 ≤ 436) :
    ∃ t, Ready e (i+4) t ∧ Segment e s t [entry e i i381] [] ∧ t.mem = s.mem ∧
      t.regs.get .rsp = addr (slot e 0) ∧ ∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k := by
  generalize st : step i381 s = t
  obtain ⟨pc,live,df,mem,next,regs⟩ := spadd h.live st.symm
  have ptr : t.regs.get .rsp = addr (slot e 0) := by
    rw [next,sp,slot,Nat.mul_zero,Nat.add_zero];exact (BitVec.ofNat_add ..).symm
  refine ⟨t,⟨?_,live,df.trans h.df,frameDepth (j := 40) ha ptr (by decide),?_⟩,
    single ha h _ op bd ⟨rfl,rfl⟩ st.symm rfl,mem,ptr,regs⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [mem];exact h.stable
def restoreLog (e : Setup) (path : Exit) : Log :=
  [entry e (restorePC path 0) i381,
    entry e (restorePC path 4) i385,
    entry e (restorePC path 6) i387,
    entry e (restorePC path 8) i389,
    entry e (restorePC path 10) i391,
    entry e (restorePC path 12) i393,
    entry e (restorePC path 13) i394]

def restoreAccess (e : Setup) :=
  [rd (slot e 0) 8,
    rd (slot e 1) 8,
    rd (slot e 2) 8,
    rd (slot e 3) 8,
    rd (slot e 4) 8,
    rd (slot e 5) 8]

structure Restored (e : Setup) (t : Cpu) : Prop where
  sp : t.regs.get .rsp = e.cpu.regs.get .rsp
  kr15 : t.regs.get .r15 = e.cpu.regs.get .r15
  kr14 : t.regs.get .r14 = e.cpu.regs.get .r14
  kr13 : t.regs.get .r13 = e.cpu.regs.get .r13
  kr12 : t.regs.get .r12 = e.cpu.regs.get .r12
  krbp : t.regs.get .rbp = e.cpu.regs.get .rbp
  krbx : t.regs.get .rbx = e.cpu.regs.get .rbx
  secure : Secured e t

theorem restore (ha : Admitted e m a) (path : Exit)
    (h0 : Ready e (restorePC path 0) s) (sp0 : s.regs.get .rsp = addr (frame e)) (sec0 : Secured e s)
    : ∃ t, Ready e (restorePC path 14) t ∧
      Segment e s t (restoreLog e path) (restoreAccess e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧ Restored e t := by
  obtain ⟨s1,h1,l1,m1,sp1,r1⟩ :=
    releaseFrame ha h0 sp0 (by unfold restorePC;cases path <;> cases e.pr <;> rfl) (by unfold restorePC;cases path <;> decide)
  have sec1 : Secured e s1 := by unfold Secured;rw [m1];exact sec0
  obtain ⟨s2,h2,l2,m2,sp2,x2,r2⟩ :=
    pop ha h1 .r15 2 (by unfold restorePC;cases path <;> cases e.pr <;> rfl)
      (by unfold restorePC;cases path <;> decide) (by decide) (j := 0) (by decide) sp1 sec1
  have sec2 : Secured e s2 := by unfold Secured;rw [m2];exact sec1
  obtain ⟨s3,h3,l3,m3,sp3,x3,r3⟩ :=
    pop ha h2 .r14 2 (by unfold restorePC;cases path <;> cases e.pr <;> rfl)
      (by unfold restorePC;cases path <;> decide) (by decide) (j := 1) (by decide) sp2 sec2
  have sec3 : Secured e s3 := by unfold Secured;rw [m3];exact sec2
  obtain ⟨s4,h4,l4,m4,sp4,x4,r4⟩ :=
    pop ha h3 .r13 2 (by unfold restorePC;cases path <;> cases e.pr <;> rfl)
      (by unfold restorePC;cases path <;> decide) (by decide) (j := 2) (by decide) sp3 sec3
  have sec4 : Secured e s4 := by unfold Secured;rw [m4];exact sec3
  obtain ⟨s5,h5,l5,m5,sp5,x5,r5⟩ :=
    pop ha h4 .r12 2 (by unfold restorePC;cases path <;> cases e.pr <;> rfl)
      (by unfold restorePC;cases path <;> decide) (by decide) (j := 3) (by decide) sp4 sec4
  have sec5 : Secured e s5 := by unfold Secured;rw [m5];exact sec4
  obtain ⟨s6,h6,l6,m6,sp6,x6,r6⟩ :=
    pop ha h5 .rbp 1 (by unfold restorePC;cases path <;> cases e.pr <;> rfl)
      (by unfold restorePC;cases path <;> decide) (by decide) (j := 4) (by decide) sp5 sec5
  have sec6 : Secured e s6 := by unfold Secured;rw [m6];exact sec5
  obtain ⟨s7,h7,l7,m7,sp7,x7,r7⟩ :=
    pop ha h6 .rbx 1 (by unfold restorePC;cases path <;> cases e.pr <;> rfl)
      (by unfold restorePC;cases path <;> decide) (by decide) (j := 5) (by decide) sp6 sec6
  have sec7 : Secured e s7 := by unfold Secured;rw [m7];exact sec6
  refine ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),?_,?_,⟨sp7.trans (returnTop ha).symm,?_,?_,?_,?_,?_,?_,sec7⟩⟩
  · rw [m7,m6,m5,m4,m3,m2,m1]
  · rw [r7 .rax (by decide) (by decide),r6 .rax (by decide) (by decide),r5 .rax (by decide) (by decide),
      r4 .rax (by decide) (by decide),r3 .rax (by decide) (by decide),r2 .rax (by decide) (by decide),
      r1 .rax (by decide)]
  · rw [r7 .r15 (by decide) (by decide),r6 .r15 (by decide) (by decide),r5 .r15 (by decide) (by decide),
      r4 .r15 (by decide) (by decide),r3 .r15 (by decide) (by decide),x2];rfl
  · rw [r7 .r14 (by decide) (by decide),r6 .r14 (by decide) (by decide),r5 .r14 (by decide) (by decide),
      r4 .r14 (by decide) (by decide),x3];rfl
  · rw [r7 .r13 (by decide) (by decide),r6 .r13 (by decide) (by decide),r5 .r13 (by decide) (by decide),
      x4];rfl
  · rw [r7 .r12 (by decide) (by decide),r6 .r12 (by decide) (by decide),x5];rfl
  · rw [r7 .rbp (by decide) (by decide),x6];rfl
  · rw [x7];rfl
def returnLog (e : Setup) (path : Exit) : Log := [entry e (restorePC path 14) i395]
def returnAccess (e : Setup) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

theorem finish (ha : Admitted e m a) (path : Exit)
    (h : Ready e (restorePC path 14) s) (r : Restored e s) :
    ∃ f, Run (fetch e) s (returnLog e path) f ∧ closes 0 (returnLog e path) = true ∧
      Returned e.env f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      fnAccessList (obs s (returnLog e path)) = returnAccess e ∧
      calls e.env (obs s (returnLog e path)) = [] ∧
      ∀ x ∈ obs s (returnLog e path), shallow e x.1 := by
  have same : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have sp : s.regs.get .rsp = addr (slot e 6) := r.sp.trans (returnTop ha)
    rw [sp,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (slotFit ha (by decide)),r.secure 6 (by decide),
      BitVec.ofNat_toNat];rfl
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by rw [same];exact ha.entry.returnCanonical
  let f := step i395 s
  have op : instrAt e.pr (restorePC path 14) = some i395 := by
    unfold restorePC;cases path <;> cases e.pr <;> rfl
  have last : Run (fetch e) s (returnLog e path) f := by
    unfold returnLog entry
    rw [← h.pc]
    exact .step h.live (getOp ha h op (by unfold restorePC;cases path <;> decide)) (.nil _)
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := BalanceChurn.step_ret_q s h.live can
  have ret : Returned e.env f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) r.sp),?_,dff.trans h.df⟩
    intro g hg
    refine (gf g (by intro eq;subst g;simp [sysvCalleeSaved] at hg)).trans ?_
    cases g <;> simp [sysvCalleeSaved] at hg
    all_goals first | exact r.krbx | exact r.krbp | exact r.kr12 | exact r.kr13 | exact r.kr14 | exact r.kr15
  refine ⟨f,last,rfl,ret,mf,gf .rax (by decide),?_,rfl,?_⟩
  · rw [returnAccess,← r.sp];rfl
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.depth

end Lantern.Proofs.X86_64.StorePrune
