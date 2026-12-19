import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Basic

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
theorem branch21 (ha : admitted e m a) (h : Ready e a s 21) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 213 else 27) ∧
      Segment e s t [entry e 21 i21] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (186) = origin e + addr 213 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 27 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (186)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 213 (by rw [bodySize];decide)
  generalize ht : step i21 s = t
  have path := single ha h i21 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 213 else 27)} := by
    rw [← ht,i21,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (186) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch36 (ha : admitted e m a) (h : Ready e a s 36) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 213 else 42) ∧
      Segment e s t [entry e 36 i36] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (171) = origin e + addr 213 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 42 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (171)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 213 (by rw [bodySize];decide)
  generalize ht : step i36 s = t
  have path := single ha h i36 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 213 else 42)} := by
    rw [← ht,i36,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (171) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch59 (ha : admitted e m a) (h : Ready e a s 59) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 92 else 61) ∧
      Segment e s t [entry e 59 i59] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (31) = origin e + addr 92 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 61 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (31)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 92 (by rw [bodySize];decide)
  generalize ht : step i59 s = t
  have path := single ha h i59 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 92 else 61)} := by
    rw [← ht,i59,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (31) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch64 (ha : admitted e m a) (h : Ready e a s 64) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 219 else 70) ∧
      Segment e s t [entry e 64 i64] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (149) = origin e + addr 219 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 70 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (149)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 219 (by rw [bodySize];decide)
  generalize ht : step i64 s = t
  have path := single ha h i64 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 219 else 70)} := by
    rw [← ht,i64,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 6 + (149) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch77 (ha : admitted e m a) (h : Ready e a s 77) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 219 else 83) ∧
      Segment e s t [entry e 77 i77] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (136) = origin e + addr 219 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 83 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (136)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 219 (by rw [bodySize];decide)
  generalize ht : step i77 s = t
  have path := single ha h i77 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 219 else 83)} := by
    rw [← ht,i77,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 6 + (136) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch129 (ha : admitted e m a) (h : Ready e a s 129) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 206 else 131) ∧
      Segment e s t [entry e 129 i129] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (75) = origin e + addr 206 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 131 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (75)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 206 (by rw [bodySize];decide)
  generalize ht : step i129 s = t
  have path := single ha h i129 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 206 else 131)} := by
    rw [← ht,i129,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (75) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch138 (ha : admitted e m a) (h : Ready e a s 138) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 189 else 140) ∧
      Segment e s t [entry e 138 i138] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (49) = origin e + addr 189 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 140 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (49)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 189 (by rw [bodySize];decide)
  generalize ht : step i138 s = t
  have path := single ha h i138 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 189 else 140)} := by
    rw [← ht,i138,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (49) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch147 (ha : admitted e m a) (h : Ready e a s 147) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 189 else 149) ∧
      Segment e s t [entry e 147 i147] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (40) = origin e + addr 189 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 149 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (40)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 189 (by rw [bodySize];decide)
  generalize ht : step i147 s = t
  have path := single ha h i147 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 189 else 149)} := by
    rw [← ht,i147,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (40) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch156 (ha : admitted e m a) (h : Ready e a s 156) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 189 else 158) ∧
      Segment e s t [entry e 156 i156] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (31) = origin e + addr 189 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 158 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (31)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 189 (by rw [bodySize];decide)
  generalize ht : step i156 s = t
  have path := single ha h i156 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 189 else 158)} := by
    rw [← ht,i156,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (31) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch169 (ha : admitted e m a) (h : Ready e a s 169) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 189 else 171) ∧
      Segment e s t [entry e 169 i169] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (18) = origin e + addr 189 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 171 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (18)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 189 (by rw [bodySize];decide)
  generalize ht : step i169 s = t
  have path := single ha h i169 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 189 else 171)} := by
    rw [← ht,i169,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (18) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem back90 (ha : admitted e m a) (h : Ready e a s 90) :
    ∃ t, Ready e a t 99 ∧ Segment e s t [entry e 90 i90] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 99 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 99 (by rw [bodySize];decide)
  generalize ht : step i90 s = t
  have path := single ha h i90 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 99} := by
    rw [← ht,i90,step_jmp_rel (7) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back204 (ha : admitted e m a) (h : Ready e a s 204) :
    ∃ t, Ready e a t 126 ∧ Segment e s t [entry e 204 i204] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-80) = origin e + addr 126 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-80)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 126 (by rw [bodySize];decide)
  generalize ht : step i204 s = t
  have path := single ha h i204 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 126} := by
    rw [← ht,i204,step_jmp_rel (-80) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩


end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
