import LanternProofs.X86_64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Initialize

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

attribute [local irreducible] baseOffset

def fallbackLog (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :=
  [entry e (pc371 e) (i371 e.pr),entry e (pc378 e) i378,entry e (pc383 e) (i383 e.pr),entry e (pc390 e) i390] ++
  if total m a < low a.preset then [] else
    [entry e (pc392 e) (i392 e.pr),entry e (pc399 e) i399,entry e (pc402 e) i402,entry e (pc406 e) i406] ++
    ((route m a 0).flatMap (lapLog e) ++ resultLog e)

def fallbackAccess (m : Lantern.Reference.Memory) (a : Args) :=
  [rd (countAddr a) 8] ++ if total m a < low a.preset then [] else
    [rd (dataAddr a) 8,rd a.epoch 8] ++ ((route m a 0).flatMap lapAccess ++ [])

theorem fallback (ha : Admitted e m a) (he : Entry m a) (h : Ready e (pc371 e) s)
    (before : Before (stack e.env) m s.mem.read) (sp : s.regs.get .rsp = addr (frame e))
    (state : s.regs.get .rbx = addr a.state) (ep : s.regs.get .rbp = addr a.epoch) :
    ∃ t, Ready e (pos e 63) t ∧ Segment e s t (fallbackLog e m a) (fallbackAccess m a) ∧
      Fixed e s t ∧ t.regs.get .rax = addr (answer m a) := by
  obtain ⟨s1,h1,p1,m1,x1,r1⟩ := run371 ha h he before state
  obtain ⟨s2,h2,p2,m2,x2,r2⟩ := run378 ha h1
  obtain ⟨s3,h3,p3,m3,x3,r3⟩ := run383 ha h2 he ((r2 .rcx (by decide)).trans x1)
  obtain ⟨s4,h4,p4,m4,r4⟩ := branchLow ha h3 x3
  have initial := p1.join (p2.join (p3.join p4))
  have mem : s4.mem = s.mem := by rw [m4,m3,m2,m1]
  have keep (k : GPR) (d : k ≠ .rax) (f : k ≠ .rcx) :
      s4.regs.get k = s.regs.get k := by rw [r4,r3,r2 k d,r1 k f]
  unfold fallbackLog fallbackAccess
  by_cases lo : total m a < low a.preset
  · rw [ite_eq_left lo] at h4
    simp only [lo,↓reduceIte,List.append_nil]
    refine ⟨_,h4,initial,⟨mem,(keep _ (by decide) (by decide)).trans sp,keep _ (by decide) (by decide)⟩,?_⟩
    rw [r4,r3,x2,short he lo];rfl
  rw [ite_eq_right lo] at h4
  simp only [lo,↓reduceIte]
  obtain ⟨s5,h5,p5,m5,x5,r5⟩ := run392 ha h4 he (by rw [mem];exact before)
    ((keep _ (by decide) (by decide)).trans state)
  obtain ⟨s6,h6,p6,m6,x6,r6⟩ := run399 ha h5
  obtain ⟨s7,h7,p7,m7,x7,r7⟩ := run402 ha h6 he (by rw [m6,m5,mem];exact before)
    (by rw [r6 _ (by decide),r5 _ (by decide),keep _ (by decide) (by decide),ep])
  obtain ⟨s8,h8,p8,m8,x8,r8⟩ := run406 ha h7
  have rest (k : GPR) (a1 : k ≠ .rax) (a2 : k ≠ .r8) (a3 : k ≠ .r9) :
      s8.regs.get k = s4.regs.get k := by rw [r8 _ a1,r7 _ a2,r6 _ a3,r5 _ a3]
  have init : Loop e s m a 0 s8 := by
    refine ⟨?_,⟨by rw [m8,m7,m6,m5,mem],?_,?_⟩,?_,?_,?_,?_⟩
    · rw [show pos e 0 = pc408 e by unfold pos pc408;cases e.pr <;> rfl];exact h8
    · rw [rest _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide),sp]
    · rw [rest _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide)]
    · rw [r8 _ (by decide),r7 _ (by decide),x6,x5,r5 _ (by decide),keep _ (by decide) (by decide),state,cursorEq,
        Nat.mul_zero,Nat.add_zero,addr,addr,addr,BitVec.ofNat_add,BitVec.add_comm]
    · rw [rest _ (by decide) (by decide) (by decide),r4,r3,r2 _ (by decide),x1,Nat.sub_zero]
    · rw [r8 _ (by decide),x7]
    · rw [x8];unfold tally;rfl
  obtain ⟨u,n,path,post,ok,_⟩ := scanExecution ha he before (beginScan (Nat.le_of_not_lt lo)) init
  obtain ⟨t,ht,fin,mem',val,other⟩ := finishCount ha ok post.ready post.count
  unfold Span at path
  refine ⟨t,ht,initial.join (p5.join (p6.join (p7.join (p8.join (path.join fin))))),
    ⟨mem'.trans post.fixed.mem,(other _ (by decide) (by decide)).trans post.fixed.sp,
      (other _ (by decide) (by decide)).trans post.fixed.kr13⟩,val⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
