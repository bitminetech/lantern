import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Basic

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
theorem branch9 (ha : admitted e m a) (h : Ready e a s 9) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 485 else 15) ∧
      Segment e s t [entry e 9 i9] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (470) = origin e + addr 485 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 15 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (470)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 485 (by rw [bodySize];decide)
  generalize ht : step i9 s = t
  have path := single ha h i9 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 485 else 15)} := by
    rw [← ht,i9,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (470) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch23 (ha : admitted e m a) (h : Ready e a s 23) (flag : Prop) [Decidable flag]
    (test : Cc.eval .a s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 491 else 29) ∧
      Segment e s t [entry e 23 i23] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (462) = origin e + addr 491 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 29 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (462)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 491 (by rw [bodySize];decide)
  generalize ht : step i23 s = t
  have path := single ha h i23 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 491 else 29)} := by
    rw [← ht,i23,step_jcc .a _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .a s.flags then s.rip + addr 6 + (462) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch87 (ha : admitted e m a) (h : Ready e a s 87) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 482 else 93) ∧
      Segment e s t [entry e 87 i87] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (389) = origin e + addr 482 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 93 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (389)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 482 (by rw [bodySize];decide)
  generalize ht : step i87 s = t
  have path := single ha h i87 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 482 else 93)} := by
    rw [← ht,i87,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (389) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch100 (ha : admitted e m a) (h : Ready e a s 100) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 482 else 106) ∧
      Segment e s t [entry e 100 i100] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (376) = origin e + addr 482 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 106 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (376)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 482 (by rw [bodySize];decide)
  generalize ht : step i100 s = t
  have path := single ha h i100 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 482 else 106)} := by
    rw [← ht,i100,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (376) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch121 (ha : admitted e m a) (h : Ready e a s 121) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 482 else 127) ∧
      Segment e s t [entry e 121 i121] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (355) = origin e + addr 482 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 127 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (355)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 482 (by rw [bodySize];decide)
  generalize ht : step i121 s = t
  have path := single ha h i121 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 482 else 127)} := by
    rw [← ht,i121,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (355) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch134 (ha : admitted e m a) (h : Ready e a s 134) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 497 else 140) ∧
      Segment e s t [entry e 134 i134] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (357) = origin e + addr 497 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 140 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (357)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 497 (by rw [bodySize];decide)
  generalize ht : step i134 s = t
  have path := single ha h i134 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 497 else 140)} := by
    rw [← ht,i134,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (357) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch151 (ha : admitted e m a) (h : Ready e a s 151) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 185 else 153) ∧
      Segment e s t [entry e 151 i151] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (32) = origin e + addr 185 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 153 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (32)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 185 (by rw [bodySize];decide)
  generalize ht : step i151 s = t
  have path := single ha h i151 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 185 else 153)} := by
    rw [← ht,i151,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (32) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch160 (ha : admitted e m a) (h : Ready e a s 160) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 175 else 162) ∧
      Segment e s t [entry e 160 i160] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (13) = origin e + addr 175 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 162 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 175 (by rw [bodySize];decide)
  generalize ht : step i160 s = t
  have path := single ha h i160 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 175 else 162)} := by
    rw [← ht,i160,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (13) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch169 (ha : admitted e m a) (h : Ready e a s 169) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 503 else 175) ∧
      Segment e s t [entry e 169 i169] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (328) = origin e + addr 503 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 175 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (328)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 503 (by rw [bodySize];decide)
  generalize ht : step i169 s = t
  have path := single ha h i169 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 503 else 175)} := by
    rw [← ht,i169,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (328) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch195 (ha : admitted e m a) (h : Ready e a s 195) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 229 else 197) ∧
      Segment e s t [entry e 195 i195] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (32) = origin e + addr 229 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 197 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (32)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 229 (by rw [bodySize];decide)
  generalize ht : step i195 s = t
  have path := single ha h i195 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 229 else 197)} := by
    rw [← ht,i195,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (32) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch204 (ha : admitted e m a) (h : Ready e a s 204) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 219 else 206) ∧
      Segment e s t [entry e 204 i204] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (13) = origin e + addr 219 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 206 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 219 (by rw [bodySize];decide)
  generalize ht : step i204 s = t
  have path := single ha h i204 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 219 else 206)} := by
    rw [← ht,i204,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (13) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch213 (ha : admitted e m a) (h : Ready e a s 213) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 503 else 219) ∧
      Segment e s t [entry e 213 i213] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (284) = origin e + addr 503 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 219 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (284)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 503 (by rw [bodySize];decide)
  generalize ht : step i213 s = t
  have path := single ha h i213 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 503 else 219)} := by
    rw [← ht,i213,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (284) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch255 (ha : admitted e m a) (h : Ready e a s 255) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 503 else 261) ∧
      Segment e s t [entry e 255 i255] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (242) = origin e + addr 503 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 261 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (242)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 503 (by rw [bodySize];decide)
  generalize ht : step i255 s = t
  have path := single ha h i255 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 503 else 261)} := by
    rw [← ht,i255,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (242) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch295 (ha : admitted e m a) (h : Ready e a s 295) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 307 else 297) ∧
      Segment e s t [entry e 295 i295] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (10) = origin e + addr 307 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 297 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (10)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 307 (by rw [bodySize];decide)
  generalize ht : step i295 s = t
  have path := single ha h i295 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 307 else 297)} := by
    rw [← ht,i295,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (10) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch301 (ha : admitted e m a) (h : Ready e a s 301) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 449 else 307) ∧
      Segment e s t [entry e 301 i301] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (142) = origin e + addr 449 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 307 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (142)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 449 (by rw [bodySize];decide)
  generalize ht : step i301 s = t
  have path := single ha h i301 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 449 else 307)} := by
    rw [← ht,i301,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 6 + (142) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch319 (ha : admitted e m a) (h : Ready e a s 319) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 328 else 321) ∧
      Segment e s t [entry e 319 i319] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 328 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 321 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 328 (by rw [bodySize];decide)
  generalize ht : step i319 s = t
  have path := single ha h i319 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 328 else 321)} := by
    rw [← ht,i319,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (7) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch324 (ha : admitted e m a) (h : Ready e a s 324) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 449 else 326) ∧
      Segment e s t [entry e 324 i324] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (123) = origin e + addr 449 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 326 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (123)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 449 (by rw [bodySize];decide)
  generalize ht : step i324 s = t
  have path := single ha h i324 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 449 else 326)} := by
    rw [← ht,i324,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (123) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch346 (ha : admitted e m a) (h : Ready e a s 346) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 352 else 348) ∧
      Segment e s t [entry e 346 i346] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (4) = origin e + addr 352 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 348 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (4)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 352 (by rw [bodySize];decide)
  generalize ht : step i346 s = t
  have path := single ha h i346 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 352 else 348)} := by
    rw [← ht,i346,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (4) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch356 (ha : admitted e m a) (h : Ready e a s 356) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 449 else 358) ∧
      Segment e s t [entry e 356 i356] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (91) = origin e + addr 449 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 358 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (91)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 449 (by rw [bodySize];decide)
  generalize ht : step i356 s = t
  have path := single ha h i356 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 449 else 358)} := by
    rw [← ht,i356,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (91) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch361 (ha : admitted e m a) (h : Ready e a s 361) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 449 else 363) ∧
      Segment e s t [entry e 361 i361] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (86) = origin e + addr 449 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 363 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (86)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 449 (by rw [bodySize];decide)
  generalize ht : step i361 s = t
  have path := single ha h i361 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 449 else 363)} := by
    rw [← ht,i361,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (86) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch393 (ha : admitted e m a) (h : Ready e a s 393) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 503 else 395) ∧
      Segment e s t [entry e 393 i393] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (108) = origin e + addr 503 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 395 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (108)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 503 (by rw [bodySize];decide)
  generalize ht : step i393 s = t
  have path := single ha h i393 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 503 else 395)} := by
    rw [← ht,i393,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (108) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch460 (ha : admitted e m a) (h : Ready e a s 460) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 465 else 462) ∧
      Segment e s t [entry e 460 i460] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (3) = origin e + addr 465 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 462 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 465 (by rw [bodySize];decide)
  generalize ht : step i460 s = t
  have path := single ha h i460 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 465 else 462)} := by
    rw [← ht,i460,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (3) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem back183 (ha : admitted e m a) (h : Ready e a s 183) :
    ∃ t, Ready e a t 148 ∧ Segment e s t [entry e 183 i183] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-37) = origin e + addr 148 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-37)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 148 (by rw [bodySize];decide)
  generalize ht : step i183 s = t
  have path := single ha h i183 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 148} := by
    rw [← ht,i183,step_jmp_rel (-37) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back227 (ha : admitted e m a) (h : Ready e a s 227) :
    ∃ t, Ready e a t 192 ∧ Segment e s t [entry e 227 i227] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-37) = origin e + addr 192 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-37)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 192 (by rw [bodySize];decide)
  generalize ht : step i227 s = t
  have path := single ha h i227 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 192} := by
    rw [← ht,i227,step_jmp_rel (-37) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back326 (ha : admitted e m a) (h : Ready e a s 326) :
    ∃ t, Ready e a t 366 ∧ Segment e s t [entry e 326 i326] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (38) = origin e + addr 366 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (38)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 366 (by rw [bodySize];decide)
  generalize ht : step i326 s = t
  have path := single ha h i326 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 366} := by
    rw [← ht,i326,step_jmp_rel (38) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back477 (ha : admitted e m a) (h : Ready e a s 477) :
    ∃ t, Ready e a t 74 ∧ Segment e s t [entry e 477 i477] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 5 + (-408) = origin e + addr 74 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 5 + (-408)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 74 (by rw [bodySize];decide)
  generalize ht : step i477 s = t
  have path := single ha h i477 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 74} := by
    rw [← ht,i477,step_jmp_rel (-408) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩


end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
