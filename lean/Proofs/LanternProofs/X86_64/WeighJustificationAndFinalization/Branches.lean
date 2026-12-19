import LanternProofs.JustificationBits
import LanternProofs.X86_64.WeighJustificationAndFinalization.Basic

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

theorem branch9 (ha : admitted e m a) (h : Ready e a s 9) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 15) ∧
      Segment e s t [entry e 9 i9] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (543) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 15 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (543)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i9 s = t
  have path := single ha h i9 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 15)} := by
    rw [← ht,i9,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (543) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch18 (ha : admitted e m a) (h : Ready e a s 18) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 24) ∧
      Segment e s t [entry e 18 i18] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (534) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 24 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (534)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i18 s = t
  have path := single ha h i18 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 24)} := by
    rw [← ht,i18,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (534) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch30 (ha : admitted e m a) (h : Ready e a s 30) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 36) ∧
      Segment e s t [entry e 30 i30] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (522) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 36 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (522)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i30 s = t
  have path := single ha h i30 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 36)} := by
    rw [← ht,i30,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (522) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch74 (ha : admitted e m a) (h : Ready e a s 74) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 126 else 76) ∧
      Segment e s t [entry e 74 i74] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (50) = origin e + addr 126 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 76 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (50)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 126 (by rw [bodySize];decide)
  generalize ht : step i74 s = t
  have path := single ha h i74 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 126 else 76)} := by
    rw [← ht,i74,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (50) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch83 (ha : admitted e m a) (h : Ready e a s 83) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 89 else 85) ∧
      Segment e s t [entry e 83 i83] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (4) = origin e + addr 89 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 85 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (4)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 89 (by rw [bodySize];decide)
  generalize ht : step i83 s = t
  have path := single ha h i83 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 89 else 85)} := by
    rw [← ht,i83,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (4) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch100 (ha : admitted e m a) (h : Ready e a s 100) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 540 else 106) ∧
      Segment e s t [entry e 100 i100] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (434) = origin e + addr 540 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 106 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (434)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 540 (by rw [bodySize];decide)
  generalize ht : step i100 s = t
  have path := single ha h i100 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 540 else 106)} := by
    rw [← ht,i100,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (434) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch112 (ha : admitted e m a) (h : Ready e a s 112) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 118) ∧
      Segment e s t [entry e 112 i112] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (440) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 118 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (440)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i112 s = t
  have path := single ha h i112 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 118)} := by
    rw [← ht,i112,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (440) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch135 (ha : admitted e m a) (h : Ready e a s 135) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 141) ∧
      Segment e s t [entry e 135 i135] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (417) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 141 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (417)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i135 s = t
  have path := single ha h i135 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 141)} := by
    rw [← ht,i135,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (417) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch144 (ha : admitted e m a) (h : Ready e a s 144) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 150) ∧
      Segment e s t [entry e 144 i144] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (408) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 150 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (408)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i144 s = t
  have path := single ha h i144 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 150)} := by
    rw [← ht,i144,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (408) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch153 (ha : admitted e m a) (h : Ready e a s 153) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 195 else 155) ∧
      Segment e s t [entry e 153 i153] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (40) = origin e + addr 195 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 155 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (40)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 195 (by rw [bodySize];decide)
  generalize ht : step i153 s = t
  have path := single ha h i153 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 195 else 155)} := by
    rw [← ht,i153,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (40) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch169 (ha : admitted e m a) (h : Ready e a s 169) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 540 else 175) ∧
      Segment e s t [entry e 169 i169] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (365) = origin e + addr 540 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 175 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (365)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 540 (by rw [bodySize];decide)
  generalize ht : step i169 s = t
  have path := single ha h i169 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 540 else 175)} := by
    rw [← ht,i169,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (365) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch181 (ha : admitted e m a) (h : Ready e a s 181) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 187) ∧
      Segment e s t [entry e 181 i181] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (371) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 187 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (371)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i181 s = t
  have path := single ha h i181 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 187)} := by
    rw [← ht,i181,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (371) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch213 (ha : admitted e m a) (h : Ready e a s 213) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 241 else 215) ∧
      Segment e s t [entry e 213 i213] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (26) = origin e + addr 241 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 215 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (26)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 241 (by rw [bodySize];decide)
  generalize ht : step i213 s = t
  have path := single ha h i213 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 241 else 215)} := by
    rw [← ht,i213,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (26) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch223 (ha : admitted e m a) (h : Ready e a s 223) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 229) ∧
      Segment e s t [entry e 223 i223] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (329) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 229 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (329)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i223 s = t
  have path := single ha h i223 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 229)} := by
    rw [← ht,i223,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (329) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch232 (ha : admitted e m a) (h : Ready e a s 232) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 241 else 234) ∧
      Segment e s t [entry e 232 i232] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 241 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 234 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 241 (by rw [bodySize];decide)
  generalize ht : step i232 s = t
  have path := single ha h i232 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 241 else 234)} := by
    rw [← ht,i232,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (7) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch252 (ha : admitted e m a) (h : Ready e a s 252) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 280 else 254) ∧
      Segment e s t [entry e 252 i252] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (26) = origin e + addr 280 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 254 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (26)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 280 (by rw [bodySize];decide)
  generalize ht : step i252 s = t
  have path := single ha h i252 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 280 else 254)} := by
    rw [← ht,i252,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (26) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch262 (ha : admitted e m a) (h : Ready e a s 262) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 268) ∧
      Segment e s t [entry e 262 i262] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (290) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 268 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (290)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i262 s = t
  have path := single ha h i262 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 268)} := by
    rw [← ht,i262,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (290) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch271 (ha : admitted e m a) (h : Ready e a s 271) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 280 else 273) ∧
      Segment e s t [entry e 271 i271] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 280 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 273 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 280 (by rw [bodySize];decide)
  generalize ht : step i271 s = t
  have path := single ha h i271 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 280 else 273)} := by
    rw [← ht,i271,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (7) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch291 (ha : admitted e m a) (h : Ready e a s 291) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 319 else 293) ∧
      Segment e s t [entry e 291 i291] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (26) = origin e + addr 319 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 293 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (26)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 319 (by rw [bodySize];decide)
  generalize ht : step i291 s = t
  have path := single ha h i291 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 319 else 293)} := by
    rw [← ht,i291,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (26) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch301 (ha : admitted e m a) (h : Ready e a s 301) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 307) ∧
      Segment e s t [entry e 301 i301] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (251) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 307 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (251)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i301 s = t
  have path := single ha h i301 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 307)} := by
    rw [← ht,i301,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (251) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch310 (ha : admitted e m a) (h : Ready e a s 310) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 319 else 312) ∧
      Segment e s t [entry e 310 i310] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 319 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 312 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 319 (by rw [bodySize];decide)
  generalize ht : step i310 s = t
  have path := single ha h i310 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 319 else 312)} := by
    rw [← ht,i310,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (7) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch330 (ha : admitted e m a) (h : Ready e a s 330) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 358 else 332) ∧
      Segment e s t [entry e 330 i330] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (26) = origin e + addr 358 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 332 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (26)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 358 (by rw [bodySize];decide)
  generalize ht : step i330 s = t
  have path := single ha h i330 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 358 else 332)} := by
    rw [← ht,i330,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (26) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch340 (ha : admitted e m a) (h : Ready e a s 340) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 558 else 346) ∧
      Segment e s t [entry e 340 i340] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (212) = origin e + addr 558 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 346 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (212)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 558 (by rw [bodySize];decide)
  generalize ht : step i340 s = t
  have path := single ha h i340 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 558 else 346)} := by
    rw [← ht,i340,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (212) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch349 (ha : admitted e m a) (h : Ready e a s 349) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 358 else 351) ∧
      Segment e s t [entry e 349 i349] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (7) = origin e + addr 358 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 351 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 358 (by rw [bodySize];decide)
  generalize ht : step i349 s = t
  have path := single ha h i349 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 358 else 351)} := by
    rw [← ht,i349,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (7) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch362 (ha : admitted e m a) (h : Ready e a s 362) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 403 else 364) ∧
      Segment e s t [entry e 362 i362] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (39) = origin e + addr 403 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 364 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (39)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 403 (by rw [bodySize];decide)
  generalize ht : step i362 s = t
  have path := single ha h i362 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 403 else 364)} := by
    rw [← ht,i362,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (39) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch450 (ha : admitted e m a) (h : Ready e a s 450) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ flag) :
    ∃ t, Ready e a t (if flag then 522 else 452) ∧
      Segment e s t [entry e 450 i450] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (70) = origin e + addr 522 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 452 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (70)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (codeLoaded ha) 522 (by rw [bodySize];decide)
  generalize ht : step i450 s = t
  have path := single ha h i450 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 522 else 452)} := by
    rw [← ht,i450,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (70) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.kept,h.df,h.frame⟩
  split <;> exact h.slot


end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
