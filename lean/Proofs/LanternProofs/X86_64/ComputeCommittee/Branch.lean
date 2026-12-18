import LanternProofs.X86_64.ComputeCommittee.Enter
import LanternProofs.X86_64.ComputeCommittee.Scalar1
import LanternProofs.X86_64.ComputeCommittee.Scalar3

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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



theorem branch41 (ha : admitted e m a) (h : Ready e a s 41) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 47 else 227) ∧
      Segment e s t [entry e 41 i41] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (180) = origin e + addr 227 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 47 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (180)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 227 (by rw [bodySize];decide)
  generalize ht : step i41 s = t
  have path := single ha h i41 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 47 else 227)} := by
    rw [← ht,i41,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 6 + (180) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch54 (ha : admitted e m a) (h : Ready e a s 54) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 60 else 220) ∧
      Segment e s t [entry e 54 i54] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (160) = origin e + addr 220 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 60 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (160)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 220 (by rw [bodySize];decide)
  generalize ht : step i54 s = t
  have path := single ha h i54 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 60 else 220)} := by
    rw [← ht,i54,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 6 + (160) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch66 (ha : admitted e m a) (h : Ready e a s 66) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 72 else 220) ∧
      Segment e s t [entry e 66 i66] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + (148) = origin e + addr 220 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 72 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + (148)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 220 (by rw [bodySize];decide)
  generalize ht : step i66 s = t
  have path := single ha h i66 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 72 else 220)} := by
    rw [← ht,i66,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 6 + (148) else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch98 (ha : admitted e m a) (h : Ready e a s 98) (flag : Prop) [Decidable flag]
    (test : Cc.eval .e s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 100 else 105) ∧
      Segment e s t [entry e 98 i98] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (5) = origin e + addr 105 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 100 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (5)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 105 (by rw [bodySize];decide)
  generalize ht : step i98 s = t
  have path := single ha h i98 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 100 else 105)} := by
    rw [← ht,i98,step_jcc .e _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .e s.flags then s.rip + addr 2 + (5) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch103 (ha : admitted e m a) (h : Ready e a s 103) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 105 else 227) ∧
      Segment e s t [entry e 103 i103] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (122) = origin e + addr 227 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 105 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (122)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 227 (by rw [bodySize];decide)
  generalize ht : step i103 s = t
  have path := single ha h i103 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 105 else 227)} := by
    rw [← ht,i103,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (122) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch122 (ha : admitted e m a) (h : Ready e a s 122) (flag : Prop) [Decidable flag]
    (test : Cc.eval .b s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 124 else 234) ∧
      Segment e s t [entry e 122 i122] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (110) = origin e + addr 234 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 124 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (110)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 234 (by rw [bodySize];decide)
  generalize ht : step i122 s = t
  have path := single ha h i122 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 124 else 234)} := by
    rw [← ht,i122,step_jcc .b _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .b s.flags then s.rip + addr 2 + (110) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch143 (ha : admitted e m a) (h : Ready e a s 143) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 145 else 203) ∧
      Segment e s t [entry e 143 i143] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (58) = origin e + addr 203 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 145 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (58)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 203 (by rw [bodySize];decide)
  generalize ht : step i143 s = t
  have path := single ha h i143 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 145 else 203)} := by
    rw [← ht,i143,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 2 + (58) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch179 (ha : admitted e m a) (h : Ready e a s 179) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 181 else 205) ∧
      Segment e s t [entry e 179 i179] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (24) = origin e + addr 205 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 2 = origin e + addr 181 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (24)) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 205 (by rw [bodySize];decide)
  generalize ht : step i179 s = t
  have path := single ha h i179 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 181 else 205)} := by
    rw [← ht,i179,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 2 + (24) else s.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

end Lantern.X86_64.ComputeCommittee
