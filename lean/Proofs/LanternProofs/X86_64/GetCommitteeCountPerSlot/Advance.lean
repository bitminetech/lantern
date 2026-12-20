import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Lap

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
theorem jump412 (ha : Admitted e m a) (h : Ready e (pos e 4) s)
    (flag : Prop) [Decidable flag] (test : Cc.eval .a s.flags = true ↔ flag) :
    ∃ t, Ready e (if flag then pos e 23 else pos e 6) t ∧
      Segment e s t [entry e (pos e 4) i412] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  exact jumpCond (n := 2) (j := pos e 23) ha h .a (17)
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> rfl) flag test

theorem jump418 (ha : Admitted e m a) (h : Ready e (pos e 10) s)
    (flag : Prop) [Decidable flag] (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e (if flag then pos e 23 else pos e 12) t ∧
      Segment e s t [entry e (pos e 10) i418] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  exact jumpCond (n := 2) (j := pos e 23) ha h .ae (11)
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> rfl) flag test

theorem jump429 (ha : Admitted e m a) (h : Ready e (pos e 21) s)
    (flag : Prop) [Decidable flag] (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e (if flag then pos e 35 else pos e 23) t ∧
      Segment e s t [entry e (pos e 21) i429] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  exact jumpCond (n := 2) (j := pos e 35) ha h .ae (12)
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> rfl) flag test

theorem jump441 (ha : Admitted e m a) (h : Ready e (pos e 33) s)
    (flag : Prop) [Decidable flag] (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e (if flag then pos e 0 else pos e 35) t ∧
      Segment e s t [entry e (pos e 33) i441] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  exact jumpCond (n := 2) (j := pos e 0) ha h .ne (-35)
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> rfl) flag test

theorem run408 (ha : Admitted e m a) (h : Ready e (pos e 0) s) (he : Entry m a) (sc : Scanning m a i) (same : Before (stack e.env) m s.mem.read)
    (ptr : s.regs.get .r9 = addr (cursor m a i)) (ep : s.regs.get .r8 = addr (u64At m a.epoch)) :
    ∃ t, Ready e (pos e 4) t ∧ Segment e s t [entry e (pos e 0) i408] [rd (cursor m a i+104) 8] ∧
      t.mem = s.mem ∧ (Cc.eval .a t.flags = true ↔ ¬entered m a i) ∧ t.regs = s.regs := by
  have room := cursorRoom he sc.index
  have atPtr : s.regs.get .r9 + 104 = addr (cursor m a i+104) := by
    rw [ptr,addr,addr,BitVec.ofNat_add];rfl
  have val : s.mem.readSize .q (s.regs.get .r9 + 104) =
      addr (u64At m (cursor m a i+104)) := by
    rw [atPtr]
    exact readWord (by have := room.2.2.1;unfold Fits at *;omega)
      (sameWord (same.state (space ha) he) (by omega) (by omega))
  generalize ht : step i408 s = t
  obtain ⟨pc,ok,df,mem,new,regs⟩ := exec408 _ _ val ep h.live ht.symm
  refine ⟨t,h.change (n := 4) pc ok df mem ?_,single ha h i408
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm ?_,mem,?_,regs⟩
  · rw [regs]
  · simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i408,Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at atPtr ⊢;exact atPtr
  · rw [new,decide_eq_true_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
    unfold entered;omega

theorem run414 (ha : Admitted e m a) (h : Ready e (pos e 6) s) (he : Entry m a) (sc : Scanning m a i) (same : Before (stack e.env) m s.mem.read)
    (ptr : s.regs.get .r9 = addr (cursor m a i)) (ep : s.regs.get .r8 = addr (u64At m a.epoch)) :
    ∃ t, Ready e (pos e 10) t ∧ Segment e s t [entry e (pos e 6) i414] [rd (cursor m a i+112) 8] ∧
      t.mem = s.mem ∧ (Cc.eval .ae t.flags = true ↔ ¬unexited m a i) ∧ t.regs = s.regs := by
  have room := cursorRoom he sc.index
  have atPtr : s.regs.get .r9 + 112 = addr (cursor m a i+112) := by
    rw [ptr,addr,addr,BitVec.ofNat_add];rfl
  have val : s.mem.readSize .q (s.regs.get .r9 + 112) =
      addr (u64At m (cursor m a i+112)) := by
    rw [atPtr]
    exact readWord (by have := room.2.2.1;unfold Fits at *;omega)
      (sameWord (same.state (space ha) he) (by omega) (by omega))
  generalize ht : step i414 s = t
  obtain ⟨pc,ok,df,mem,new,regs⟩ := exec414 _ _ ep val h.live ht.symm
  refine ⟨t,h.change (n := 4) pc ok df mem ?_,single ha h i414
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm ?_,mem,?_,regs⟩
  · rw [regs]
  · simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i414,Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at atPtr ⊢;exact atPtr
  · rw [new,decide_eq_true_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
    unfold unexited;omega

theorem run423 (ha : Admitted e m a) (h : Ready e (pos e 15) s)  :
    ∃ t, Ready e (pos e 21) t ∧ Segment e s t [entry e (pos e 15) (i423 e.pr)] [] ∧
      t.mem = s.mem ∧ (Cc.eval .ae t.flags = true ↔ cutoff a.preset ≤ (s.regs.get .rax).toNat) ∧ t.regs = s.regs := by
  generalize ht : step (i423 e.pr) s = t
  obtain ⟨pc,ok,df,mem,new,regs⟩ := exec423 e.pr h.live ht.symm
  refine ⟨t,h.change (n := 6) pc ok df mem ?_,single ha h (i423 e.pr)
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm ?_,mem,?_,regs⟩
  · rw [regs]
  · cases e.pr <;> rfl
  · rw [new,decide_eq_true_eq,ha.preset]

theorem run420 (ha : Admitted e m a) (h : Ready e (pos e 12) s)  :
    ∃ t, Ready e (pos e 15) t ∧ Segment e s t [entry e (pos e 12) i420] [] ∧
      t.mem = s.mem ∧ (t.regs.get .rax = s.regs.get .rax + 1) ∧ ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g := by
  generalize ht : step i420 s = t
  obtain ⟨pc,ok,df,mem,new,regs⟩ := exec420 h.live ht.symm
  refine ⟨t,h.change (n := 3) pc ok df mem ?_,single ha h i420
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm ?_,mem,?_,regs⟩
  · exact regs .rsp (by decide)
  · rfl
  · exact new

theorem run431 (ha : Admitted e m a) (h : Ready e (pos e 23) s)  :
    ∃ t, Ready e (pos e 30) t ∧ Segment e s t [entry e (pos e 23) i431] [] ∧
      t.mem = s.mem ∧ (t.regs.get .r9 = s.regs.get .r9 + 128) ∧ ∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g := by
  generalize ht : step i431 s = t
  obtain ⟨pc,ok,df,mem,new,regs⟩ := exec431 h.live ht.symm
  refine ⟨t,h.change (n := 7) pc ok df mem ?_,single ha h i431
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm ?_,mem,?_,regs⟩
  · exact regs .rsp (by decide)
  · rfl
  · exact new

theorem run438 (ha : Admitted e m a) (h : Ready e (pos e 30) s)  :
    ∃ t, Ready e (pos e 33) t ∧ Segment e s t [entry e (pos e 30) i438] [] ∧
      t.mem = s.mem ∧ (t.regs.get .rcx = s.regs.get .rcx - 1 ∧ Cc.eval .ne t.flags = decide (s.regs.get .rcx - 1 ≠ 0)) ∧ ∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g := by
  generalize ht : step i438 s = t
  obtain ⟨pc,ok,df,mem,new,cc,regs⟩ := exec438 h.live ht.symm
  refine ⟨t,h.change (n := 3) pc ok df mem ?_,single ha h i438
    (by unfold pos;cases e.pr <;> rfl) (by unfold pos;cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm ?_,mem,?_,regs⟩
  · exact regs .rsp (by decide)
  · rfl
  · exact ⟨new,cc⟩


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
