import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Basic

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

theorem branch32 (ha : admitted e m a) (h : Ready e a s 32) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 154 else 34) ∧
      Segment e s t [entry e 32 i32] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (120) = origin e + addr 154 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 34 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (120)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 154 (by rw [bodySize];decide)
  generalize ht : step i32 s = t
  have path := single ha h i32 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 154 else 34)} := by
    rw [← ht,i32,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (120) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch65 (ha : admitted e m a) (h : Ready e a s 65) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 144 else 67) ∧
      Segment e s t [entry e 65 i65] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (77) = origin e + addr 144 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 67 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (77)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 144 (by rw [bodySize];decide)
  generalize ht : step i65 s = t
  have path := single ha h i65 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 144 else 67)} := by
    rw [← ht,i65,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (77) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch74 (ha : admitted e m a) (h : Ready e a s 74) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 154 else 76) ∧
      Segment e s t [entry e 74 i74] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (78) = origin e + addr 154 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 76 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (78)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 154 (by rw [bodySize];decide)
  generalize ht : step i74 s = t
  have path := single ha h i74 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 154 else 76)} := by
    rw [← ht,i74,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (78) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch83 (ha : admitted e m a) (h : Ready e a s 83) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 144 else 85) ∧
      Segment e s t [entry e 83 i83] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (59) = origin e + addr 144 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 85 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (59)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 144 (by rw [bodySize];decide)
  generalize ht : step i83 s = t
  have path := single ha h i83 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 144 else 85)} := by
    rw [← ht,i83,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (59) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch119 (ha : admitted e m a) (h : Ready e a s 119) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 124 else 121) ∧
      Segment e s t [entry e 119 i119] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (3) = origin e + addr 124 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 121 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 124 (by rw [bodySize];decide)
  generalize ht : step i119 s = t
  have path := single ha h i119 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 124 else 121)} := by
    rw [← ht,i119,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (3) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch130 (ha : admitted e m a) (h : Ready e a s 130) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 226 else 132) ∧
      Segment e s t [entry e 130 i130] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (94) = origin e + addr 226 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 132 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (94)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 226 (by rw [bodySize];decide)
  generalize ht : step i130 s = t
  have path := single ha h i130 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 226 else 132)} := by
    rw [← ht,i130,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (94) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch164 (ha : admitted e m a) (h : Ready e a s 164) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 216 else 166) ∧
      Segment e s t [entry e 164 i164] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (50) = origin e + addr 216 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 166 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (50)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 216 (by rw [bodySize];decide)
  generalize ht : step i164 s = t
  have path := single ha h i164 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 216 else 166)} := by
    rw [← ht,i164,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (50) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch186 (ha : admitted e m a) (h : Ready e a s 186) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 216 else 188) ∧
      Segment e s t [entry e 186 i186] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (28) = origin e + addr 216 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 188 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (28)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 216 (by rw [bodySize];decide)
  generalize ht : step i186 s = t
  have path := single ha h i186 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 216 else 188)} := by
    rw [← ht,i186,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (28) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem back152 (ha : admitted e m a) (h : Ready e a s 152) :
    ∃ t, Ready e a t 29 ∧ Segment e s t [entry e 152 i152] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-125) = origin e + addr 29 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-125)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 29 (by rw [bodySize];decide)
  generalize ht : step i152 s = t
  have path := single ha h i152 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 29} := by
    rw [← ht,i152,step_jmp_rel (-125) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back214 (ha : admitted e m a) (h : Ready e a s 214) :
    ∃ t, Ready e a t 183 ∧ Segment e s t [entry e 214 i214] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-33) = origin e + addr 183 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-33)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 183 (by rw [bodySize];decide)
  generalize ht : step i214 s = t
  have path := single ha h i214 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 183} := by
    rw [← ht,i214,step_jmp_rel (-33) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩


end Lantern.Proofs.X86_64.ProcessPendingConsolidations
