import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Basic

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
theorem branch9 (ha : admitted e m a) (h : Ready e a s 9) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 413 else 15) ∧
      Segment e s t [entry e 9 i9] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (398) = origin e + addr 413 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 15 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (398)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 413 (by rw [bodySize];decide)
  generalize ht : step i9 s = t
  have path := single ha h i9 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 413 else 15)} := by
    rw [← ht,i9,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (398) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch23 (ha : admitted e m a) (h : Ready e a s 23) (flag : Prop) [Decidable flag]
    (test : Cc.eval .a s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 419 else 29) ∧
      Segment e s t [entry e 23 i23] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (390) = origin e + addr 419 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 29 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (390)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 419 (by rw [bodySize];decide)
  generalize ht : step i23 s = t
  have path := single ha h i23 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 419 else 29)} := by
    rw [← ht,i23,step_jcc .a _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .a s.flags then s.rip + addr 6 + (390) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch87 (ha : admitted e m a) (h : Ready e a s 87) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 410 else 93) ∧
      Segment e s t [entry e 87 i87] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (317) = origin e + addr 410 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 93 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (317)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 410 (by rw [bodySize];decide)
  generalize ht : step i87 s = t
  have path := single ha h i87 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 410 else 93)} := by
    rw [← ht,i87,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (317) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch100 (ha : admitted e m a) (h : Ready e a s 100) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 410 else 106) ∧
      Segment e s t [entry e 100 i100] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (304) = origin e + addr 410 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 106 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (304)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 410 (by rw [bodySize];decide)
  generalize ht : step i100 s = t
  have path := single ha h i100 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 410 else 106)} := by
    rw [← ht,i100,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (304) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch121 (ha : admitted e m a) (h : Ready e a s 121) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 410 else 127) ∧
      Segment e s t [entry e 121 i121] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (283) = origin e + addr 410 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 127 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (283)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 410 (by rw [bodySize];decide)
  generalize ht : step i121 s = t
  have path := single ha h i121 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 410 else 127)} := by
    rw [← ht,i121,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (283) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch134 (ha : admitted e m a) (h : Ready e a s 134) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 425 else 140) ∧
      Segment e s t [entry e 134 i134] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (285) = origin e + addr 425 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 140 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (285)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 425 (by rw [bodySize];decide)
  generalize ht : step i134 s = t
  have path := single ha h i134 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 425 else 140)} := by
    rw [← ht,i134,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (285) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch161 (ha : admitted e m a) (h : Ready e a s 161) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 195 else 163) ∧
      Segment e s t [entry e 161 i161] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (32) = origin e + addr 195 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 163 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (32)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 195 (by rw [bodySize];decide)
  generalize ht : step i161 s = t
  have path := single ha h i161 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 195 else 163)} := by
    rw [← ht,i161,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (32) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch170 (ha : admitted e m a) (h : Ready e a s 170) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 185 else 172) ∧
      Segment e s t [entry e 170 i170] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (13) = origin e + addr 185 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 172 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 185 (by rw [bodySize];decide)
  generalize ht : step i170 s = t
  have path := single ha h i170 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 185 else 172)} := by
    rw [← ht,i170,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (13) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch179 (ha : admitted e m a) (h : Ready e a s 179) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 431 else 185) ∧
      Segment e s t [entry e 179 i179] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (246) = origin e + addr 431 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 185 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (246)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 431 (by rw [bodySize];decide)
  generalize ht : step i179 s = t
  have path := single ha h i179 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 431 else 185)} := by
    rw [← ht,i179,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (246) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch205 (ha : admitted e m a) (h : Ready e a s 205) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 239 else 207) ∧
      Segment e s t [entry e 205 i205] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (32) = origin e + addr 239 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 207 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (32)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 239 (by rw [bodySize];decide)
  generalize ht : step i205 s = t
  have path := single ha h i205 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 239 else 207)} := by
    rw [← ht,i205,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (32) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch214 (ha : admitted e m a) (h : Ready e a s 214) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 229 else 216) ∧
      Segment e s t [entry e 214 i214] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (13) = origin e + addr 229 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 216 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (13)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 229 (by rw [bodySize];decide)
  generalize ht : step i214 s = t
  have path := single ha h i214 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 229 else 216)} := by
    rw [← ht,i214,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (13) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch223 (ha : admitted e m a) (h : Ready e a s 223) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 431 else 229) ∧
      Segment e s t [entry e 223 i223] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (202) = origin e + addr 431 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 229 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (202)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 431 (by rw [bodySize];decide)
  generalize ht : step i223 s = t
  have path := single ha h i223 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 431 else 229)} := by
    rw [← ht,i223,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (202) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch277 (ha : admitted e m a) (h : Ready e a s 277) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 377 else 279) ∧
      Segment e s t [entry e 277 i277] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (98) = origin e + addr 377 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 279 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (98)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 377 (by rw [bodySize];decide)
  generalize ht : step i277 s = t
  have path := single ha h i277 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 377 else 279)} := by
    rw [← ht,i277,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (98) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch286 (ha : admitted e m a) (h : Ready e a s 286) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 377 else 288) ∧
      Segment e s t [entry e 286 i286] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (89) = origin e + addr 377 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 288 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (89)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 377 (by rw [bodySize];decide)
  generalize ht : step i286 s = t
  have path := single ha h i286 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 377 else 288)} := by
    rw [← ht,i286,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (89) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch321 (ha : admitted e m a) (h : Ready e a s 321) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 431 else 323) ∧
      Segment e s t [entry e 321 i321] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (108) = origin e + addr 431 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 323 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (108)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 431 (by rw [bodySize];decide)
  generalize ht : step i321 s = t
  have path := single ha h i321 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 431 else 323)} := by
    rw [← ht,i321,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (108) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch388 (ha : admitted e m a) (h : Ready e a s 388) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 393 else 390) ∧
      Segment e s t [entry e 388 i388] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (3) = origin e + addr 393 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 390 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 393 (by rw [bodySize];decide)
  generalize ht : step i388 s = t
  have path := single ha h i388 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 393 else 390)} := by
    rw [← ht,i388,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (3) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem back193 (ha : admitted e m a) (h : Ready e a s 193) :
    ∃ t, Ready e a t 158 ∧ Segment e s t [entry e 193 i193] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-37) = origin e + addr 158 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-37)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 158 (by rw [bodySize];decide)
  generalize ht : step i193 s = t
  have path := single ha h i193 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 158} := by
    rw [← ht,i193,step_jmp_rel (-37) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back237 (ha : admitted e m a) (h : Ready e a s 237) :
    ∃ t, Ready e a t 202 ∧ Segment e s t [entry e 237 i237] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-37) = origin e + addr 202 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-37)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 202 (by rw [bodySize];decide)
  generalize ht : step i237 s = t
  have path := single ha h i237 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 202} := by
    rw [← ht,i237,step_jmp_rel (-37) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩

theorem back405 (ha : admitted e m a) (h : Ready e a s 405) :
    ∃ t, Ready e a t 74 ∧ Segment e s t [entry e 405 i405] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 5 + (-336) = origin e + addr 74 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 5 + (-336)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 74 (by rw [bodySize];decide)
  generalize ht : step i405 s = t
  have path := single ha h i405 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr 74} := by
    rw [← ht,i405,step_jmp_rel (-336) h.live can]
    exact congrArg s.setRip jump
  exact ⟨t,by rw [eq];exact ⟨rfl,h.live,h.slot,h.kept,h.df,h.frame⟩,path,by rw [eq],by rw [eq]⟩


end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
