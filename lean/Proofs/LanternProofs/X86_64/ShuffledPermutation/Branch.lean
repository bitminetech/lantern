import LanternProofs.X86_64.ShuffledPermutation.Enter
import LanternProofs.X86_64.ShuffledPermutation.Scalar1
import LanternProofs.X86_64.ShuffledPermutation.Scalar3

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))


variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1


def Keep (s t : Cpu) := ∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g

theorem Keep.update (h : Keep s t) (d : GPR) (hd : d ∉ sysvCalleeSaved)
    (rest : ∀ g, g ≠ d → b.regs.get g = t.regs.get g) : Keep s b :=
  fun g hg => (rest g (by intro eq;subst g;contradiction)).trans (h g hg)

theorem Keep.trans (h : Keep s t) (k : Keep t b) : Keep s b :=
  fun g hg => (k g hg).trans (h g hg)



theorem branch38 (ha : admitted e m a) (h : Ready e a s 38) (flag : Prop) [Decidable flag]
    (test : Cc.eval .a s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 44 else 408) ∧
      Segment e s t [entry e 38 i38] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (364) = origin e + addr 408 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 44 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (364)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 408 (by rw [bodySize];decide)
  generalize ht : step i38 s = t
  have path := single ha h i38 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 44 else 408)} := by
    rw [← ht,i38,step_jcc .a _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .a s.flags then s.rip + addr 6 + (364) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch71 (ha : admitted e m a) (h : Ready e a s 71) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 77 else 428) ∧
      Segment e s t [entry e 71 i71] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (351) = origin e + addr 428 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 77 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (351)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 428 (by rw [bodySize];decide)
  generalize ht : step i71 s = t
  have path := single ha h i71 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 77 else 428)} := by
    rw [← ht,i71,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (351) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch89 (ha : admitted e m a) (h : Ready e a s 89) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 95 else 428) ∧
      Segment e s t [entry e 89 i89] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (333) = origin e + addr 428 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 95 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (333)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 428 (by rw [bodySize];decide)
  generalize ht : step i89 s = t
  have path := single ha h i89 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 95 else 428)} := by
    rw [← ht,i89,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 6 + (333) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch110 (ha : admitted e m a) (h : Ready e a s 110) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 116 else 391) ∧
      Segment e s t [entry e 110 i110] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (275) = origin e + addr 391 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 116 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (275)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 391 (by rw [bodySize];decide)
  generalize ht : step i110 s = t
  have path := single ha h i110 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 116 else 391)} := by
    rw [← ht,i110,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 6 + (275) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch133 (ha : admitted e m a) (h : Ready e a s 133) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 135 else 122) ∧
      Segment e s t [entry e 133 i133] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-13) = origin e + addr 122 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 135 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-13)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 122 (by rw [bodySize];decide)
  generalize ht : step i133 s = t
  have path := single ha h i133 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 135 else 122)} := by
    rw [← ht,i133,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (-13) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch182 (ha : admitted e m a) (h : Ready e a s 182) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 188 else 391) ∧
      Segment e s t [entry e 182 i182] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (203) = origin e + addr 391 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 188 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (203)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 391 (by rw [bodySize];decide)
  generalize ht : step i182 s = t
  have path := single ha h i182 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 188 else 391)} := by
    rw [← ht,i182,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + (203) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch253 (ha : admitted e m a) (h : Ready e a s 253) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 255 else 309) ∧
      Segment e s t [entry e 253 i253] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (54) = origin e + addr 309 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 255 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (54)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 309 (by rw [bodySize];decide)
  generalize ht : step i253 s = t
  have path := single ha h i253 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 255 else 309)} := by
    rw [← ht,i253,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (54) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch381 (ha : admitted e m a) (h : Ready e a s 381) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 383 else 312) ∧
      Segment e s t [entry e 381 i381] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-71) = origin e + addr 312 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 383 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-71)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 312 (by rw [bodySize];decide)
  generalize ht : step i381 s = t
  have path := single ha h i381 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 383 else 312)} := by
    rw [← ht,i381,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (-71) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

end Lantern.X86_64.ShuffledPermutation
