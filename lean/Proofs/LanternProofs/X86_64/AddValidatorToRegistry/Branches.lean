import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem branch17 (ha : admitted e m a) (h : Ready e a s 17) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 471 else 23) ∧
      Segment e s t [entry e 17 i17] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (448) = origin e + addr 471 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 23 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (448)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 471 (by rw [bodySize];decide)
  generalize ht : step i17 s = t
  have path := single ha h i17 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 471 else 23)} := by
    rw [← ht,i17,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 6 + (448) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch44 (ha : admitted e m a) (h : Ready e a s 44) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 471 else 50) ∧
      Segment e s t [entry e 44 i44] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (421) = origin e + addr 471 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 50 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (421)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 471 (by rw [bodySize];decide)
  generalize ht : step i44 s = t
  have path := single ha h i44 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 471 else 50)} := by
    rw [← ht,i44,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (421) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch71 (ha : admitted e m a) (h : Ready e a s 71) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 471 else 77) ∧
      Segment e s t [entry e 71 i71] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (394) = origin e + addr 471 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 77 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (394)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 471 (by rw [bodySize];decide)
  generalize ht : step i71 s = t
  have path := single ha h i71 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 471 else 77)} := by
    rw [← ht,i71,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (394) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch92 (ha : admitted e m a) (h : Ready e a s 92) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 250 else 98) ∧
      Segment e s t [entry e 92 i92] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (152) = origin e + addr 250 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 98 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (152)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 250 (by rw [bodySize];decide)
  generalize ht : step i92 s = t
  have path := single ha h i92 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 250 else 98)} := by
    rw [← ht,i92,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 6 + (152) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch115 (ha : admitted e m a) (h : Ready e a s 115) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 471 else 121) ∧
      Segment e s t [entry e 115 i115] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (350) = origin e + addr 471 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 121 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (350)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 471 (by rw [bodySize];decide)
  generalize ht : step i115 s = t
  have path := single ha h i115 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 471 else 121)} := by
    rw [← ht,i115,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (350) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch138 (ha : admitted e m a) (h : Ready e a s 138) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 471 else 144) ∧
      Segment e s t [entry e 138 i138] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (327) = origin e + addr 471 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 144 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (327)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 471 (by rw [bodySize];decide)
  generalize ht : step i138 s = t
  have path := single ha h i138 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 471 else 144)} := by
    rw [← ht,i138,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (327) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch169 (ha : admitted e m a) (h : Ready e a s 169) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 471 else 175) ∧
      Segment e s t [entry e 169 i169] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (296) = origin e + addr 471 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 175 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (296)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 471 (by rw [bodySize];decide)
  generalize ht : step i169 s = t
  have path := single ha h i169 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 471 else 175)} := by
    rw [← ht,i169,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (296) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

end Lantern.Proofs.X86_64.AddValidatorToRegistry
