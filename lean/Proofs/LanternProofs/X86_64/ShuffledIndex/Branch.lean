import LanternProofs.X86_64.ShuffledIndex.Enter
import LanternProofs.X86_64.ShuffledIndex.Scalar1
import LanternProofs.X86_64.ShuffledIndex.Scalar3

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


theorem branch26 (ha : admitted e m a) (h : Ready e a s 26) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 32 else 271) ∧
      Segment e s t [entry e 26 i26] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + 239 = origin e + addr 271 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 32 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + 239) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 271 (by rw [bodySize];decide)
  generalize ht : step i26 s = t
  have path := single ha h i26 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 32 else 271)} := by
    rw [← ht,i26,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + 239 else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch40 (ha : admitted e m a) (h : Ready e a s 40) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ne s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 46 else 271) ∧
      Segment e s t [entry e 40 i40] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + 225 = origin e + addr 271 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 46 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + 225) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 271 (by rw [bodySize];decide)
  generalize ht : step i40 s = t
  have path := single ha h i40 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 46 else 271)} := by
    rw [← ht,i40,step_jcc .ne _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ne s.flags then s.rip + addr 6 + 225 else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

theorem branch88 (ha : admitted e m a) (h : Ready e a s 88) (flag : Prop) [Decidable flag]
    (test : Cc.eval .ae s.flags = true ↔ ¬flag) :
    ∃ t, Ready e a t (if flag then 94 else 251) ∧
      Segment e s t [entry e 88 i88] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 6 + 157 = origin e + addr 251 := by rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : s.rip + addr 6 = origin e + addr 94 := by rw [h.pc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 6 + 157) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (initial ha).1 251 (by rw [bodySize];decide)
  generalize ht : step i88 s = t
  have path := single ha h i88 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {s with rip := origin e + addr (if flag then 94 else 251)} := by
    rw [← ht,i88,step_jcc .ae _ h.live (fun _ => can)]
    change s.setRip (if Cc.eval .ae s.flags then s.rip + addr 6 + 157 else s.rip + addr 6) = _
    rw [jump,fall]
    by_cases ok : flag <;> simp [test,ok] <;> rfl
  refine ⟨t,?_,path,by rw [eq],by rw [eq]⟩
  rw [eq]
  refine ⟨rfl,h.live,?_,h.fp,h.df,h.frame⟩
  split <;> exact h.slot

end Lantern.X86_64.ShuffledIndex
