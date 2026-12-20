import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Header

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
abbrev pc371 (_e : Setup) := 371
abbrev pc378 (_e : Setup) := 378
abbrev pc383 (_e : Setup) := 383
abbrev pc390 (e : Setup) := (if e.pr = .mainnet then 390 else 387)
abbrev pc392 (e : Setup) := (if e.pr = .mainnet then 392 else 389)
abbrev pc399 (e : Setup) := (if e.pr = .mainnet then 399 else 396)
abbrev pc402 (e : Setup) := (if e.pr = .mainnet then 402 else 399)
abbrev pc406 (e : Setup) := (if e.pr = .mainnet then 406 else 403)
abbrev pc408 (e : Setup) := (if e.pr = .mainnet then 408 else 405)

theorem run371 (ha : Admitted e m a) (h : Ready e (pc371 e) s) (he : Entry m a) (before : Before (stack e.env) m s.mem.read)
    (ptr : s.regs.get .rbx = addr a.state) :
    ∃ t, Ready e (pc378 e) t ∧ Segment e s t [entry e (pc371 e) (i371 e.pr)] [rd (countAddr a) 8] ∧
      t.mem = s.mem ∧ (t.regs.get .rcx = addr (total m a)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  generalize ht : step (i371 e.pr) s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec371 e.pr h.live ht.symm
  have input := countInput he
  have loc : s.regs.get .rbx + (if e.pr = .mainnet then 524592 else 4400) = addr (countAddr a) := by
    rw [ptr]
    unfold countAddr countOffset
    rw [← ha.preset,addr,addr,BitVec.ofNat_add];cases e.pr <;> rfl
  rw [loc,readWord input.fit (input.agree (space ha) before)] at x
  refine ⟨t,?_,single ha h (i371 e.pr) (by unfold pc371;cases e.pr <;> rfl)
    (by unfold pc371;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc378 e = pc371 e + 7 by unfold pc378 pc371;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · cases hp : e.pr <;> rw [hp] at loc <;> simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i371,Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc ⊢ <;> exact loc

theorem run378 (ha : Admitted e m a) (h : Ready e (pc378 e) s)  :
    ∃ t, Ready e (pc383 e) t ∧ Segment e s t [entry e (pc378 e) i378] [] ∧
      t.mem = s.mem ∧ (t.regs.get .rax = 1) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  generalize ht : step i378 s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec378 h.live ht.symm
  refine ⟨t,?_,single ha h i378 (by unfold pc378;cases e.pr <;> rfl)
    (by unfold pc378;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc383 e = pc378 e + 5 by unfold pc383 pc378;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · cases e.pr <;> rfl

theorem run383 (ha : Admitted e m a) (h : Ready e (pc383 e) s) (he : Entry m a) (value : s.regs.get .rcx = addr (total m a)) :
    ∃ t, Ready e (pc390 e) t ∧ Segment e s t [entry e (pc383 e) (i383 e.pr)] [] ∧
      t.mem = s.mem ∧ (Cc.eval .b t.flags = true ↔ total m a < low a.preset) ∧ t.regs = s.regs := by
  generalize ht : step (i383 e.pr) s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec383 e.pr h.live ht.symm
  rw [value,inputCount he,ha.preset] at x
  refine ⟨t,?_,single ha h (i383 e.pr) (by unfold pc383;cases e.pr <;> rfl)
    (by unfold pc383;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc390 e = pc383 e + (if e.pr = .mainnet then 7 else 4) by unfold pc390 pc383;cases e.pr <;> rfl]
    exact h.change pc ok df mem (by rw [r])
  · cases e.pr <;> rfl

theorem run392 (ha : Admitted e m a) (h : Ready e (pc392 e) s) (he : Entry m a) (before : Before (stack e.env) m s.mem.read)
    (ptr : s.regs.get .rbx = addr a.state) :
    ∃ t, Ready e (pc399 e) t ∧ Segment e s t [entry e (pc392 e) (i392 e.pr)] [rd (dataAddr a) 8] ∧
      t.mem = s.mem ∧ (t.regs.get .r9 = addr (baseOffset m a)) ∧ ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  generalize ht : step (i392 e.pr) s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec392 e.pr h.live ht.symm
  have input := baseInput he
  have loc : s.regs.get .rbx + (if e.pr = .mainnet then 524584 else 4392) = addr (dataAddr a) := by
    rw [ptr]
    unfold dataAddr dataOffset
    rw [← ha.preset,addr,addr,BitVec.ofNat_add];cases e.pr <;> rfl
  rw [loc,readWord input.fit (input.agree (space ha) before)] at x
  refine ⟨t,?_,single ha h (i392 e.pr) (by unfold pc392;cases e.pr <;> rfl)
    (by unfold pc392;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc399 e = pc392 e + 7 by unfold pc399 pc392;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · cases hp : e.pr <;> rw [hp] at loc <;> simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i392,Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc ⊢ <;> exact loc

theorem run399 (ha : Admitted e m a) (h : Ready e (pc399 e) s)  :
    ∃ t, Ready e (pc402 e) t ∧ Segment e s t [entry e (pc399 e) i399] [] ∧
      t.mem = s.mem ∧ (t.regs.get .r9 = s.regs.get .r9 + s.regs.get .rbx) ∧ ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  generalize ht : step i399 s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec399 h.live ht.symm
  refine ⟨t,?_,single ha h i399 (by unfold pc399;cases e.pr <;> rfl)
    (by unfold pc399;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc402 e = pc399 e + 3 by unfold pc402 pc399;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · cases e.pr <;> rfl

theorem run402 (ha : Admitted e m a) (h : Ready e (pc402 e) s) (he : Entry m a) (before : Before (stack e.env) m s.mem.read)
    (ptr : s.regs.get .rbp = addr a.epoch) :
    ∃ t, Ready e (pc406 e) t ∧ Segment e s t [entry e (pc402 e) i402] [rd (a.epoch) 8] ∧
      t.mem = s.mem ∧ (t.regs.get .r8 = addr (u64At m a.epoch)) ∧ ∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g := by
  generalize ht : step i402 s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec402 h.live ht.symm
  have input := epochInput he
  rw [ptr,readWord input.fit (input.agree (space ha) before)] at x
  refine ⟨t,?_,single ha h i402 (by unfold pc402;cases e.pr <;> rfl)
    (by unfold pc402;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc406 e = pc402 e + 4 by unfold pc406 pc402;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i402,Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at ptr ⊢ ; exact ptr

theorem run406 (ha : Admitted e m a) (h : Ready e (pc406 e) s)  :
    ∃ t, Ready e (pc408 e) t ∧ Segment e s t [entry e (pc406 e) i406] [] ∧
      t.mem = s.mem ∧ (t.regs.get .rax = 0) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  generalize ht : step i406 s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec406 h.live ht.symm
  refine ⟨t,?_,single ha h i406 (by unfold pc406;cases e.pr <;> rfl)
    (by unfold pc406;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc408 e = pc406 e + 2 by unfold pc408 pc406;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · cases e.pr <;> rfl

theorem branchLow (ha : Admitted e m a) (h : Ready e (pc390 e) s)
    (test : Cc.eval .b s.flags = true ↔ total m a < low a.preset) :
    ∃ t, Ready e (if total m a < low a.preset then pos e 63 else pc392 e) t ∧
      Segment e s t [entry e (pc390 e) i390] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  rw [show pc392 e = pc390 e + 2 by unfold pc392 pc390;cases e.pr <;> rfl]
  exact jumpCond (n := 2) (j := pos e 63) ha h .b 79 (by unfold pc390;cases e.pr <;> rfl)
    (by unfold pc390;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos pc390;cases e.pr <;> rfl) _ test

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
