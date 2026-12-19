import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
theorem branch28 (ha : admitted e m a) (h : Ready e a s 28) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 53 else 30) ∧
      Segment e s t [entry e 28 i28] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (23) = origin e + addr 53 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 30 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 53 (by rw [bodySize];decide)
  generalize ht : step i28 s = t
  have path := single ha h i28 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 53 else 30)} := by
    rw [← ht,i28,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (23) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch34 (ha : admitted e m a) (h : Ready e a s 34) (flag : Prop) [Decidable flag]
    (test : Cc.eval .a s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 43 else 36) ∧
      Segment e s t [entry e 34 i34] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 43 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 36 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 43 (by rw [bodySize];decide)
  generalize ht : step i34 s = t
  have path := single ha h i34 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 43 else 36)} := by
    rw [← ht,i34,step_jcc .a _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .a s.flags then s.rip + addr 2 + (7) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch41 (ha : admitted e m a) (h : Ready e a s 41) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 94 else 43) ∧
      Segment e s t [entry e 41 i41] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (51) = origin e + addr 94 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 43 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (51)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 94 (by rw [bodySize];decide)
  generalize ht : step i41 s = t
  have path := single ha h i41 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 94 else 43)} := by
    rw [← ht,i41,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (51) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch70 (ha : admitted e m a) (h : Ready e a s 70) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 364 else 76) ∧
      Segment e s t [entry e 70 i70] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (288) = origin e + addr 364 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 76 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (288)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 364 (by rw [bodySize];decide)
  generalize ht : step i70 s = t
  have path := single ha h i70 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 364 else 76)} := by
    rw [← ht,i70,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (288) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem back (ha : admitted e m a) (h : Ready e a s 51) :
    ∃ t, Ready e a t 25 ∧ Segment e s t [entry e 51 i51] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-28) = origin e + addr 25 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-28)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 25 (by rw [bodySize];decide)
  generalize ht : step i51 s = t
  have path := single ha h i51 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 25} := by
    rw [← ht,i51,step_jmp_rel (-28) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
