import LanternProofs.X86_64.GetDomain.Tail

namespace Lantern.X86_64.GetDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  ForkDataRoot.closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1

theorem Segment.height (h : Segment e s t l xs) : stackUse e (obs s l) ≤ 592 := by
  apply stackUse_le_of_all
  intro x hx
  rw [h.sp x hx]
  bv_omega

theorem heightAppend (e : Env) (l r : List (Cpu × Instr))
    (hl : stackUse e l ≤ 592) (hr : stackUse e r ≤ 592) :
    stackUse e (l++r) ≤ 592 := by
  let add := fun (a : Nat) (x : Cpu × Instr) => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat
  have aux (l : List (Cpu × Instr)) (a b : Nat) :
      l.foldl add (max a b) = max a (l.foldl add b) := by
    induction l generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons]
      simp only [add,Nat.max_assoc] at ih ⊢
      exact ih _
  change (l++r).foldl add 0 ≤ _
  rw [List.foldl_append]
  have x := aux r (l.foldl add 0) 0
  rw [Nat.max_zero] at x
  rw [x]
  exact Nat.max_le.mpr ⟨hl,hr⟩

theorem Transfer.data (ha : admitted e m a) (h : Transfer e m a t) (w : Bool) (l : List (Cpu × Instr)) :
    dataBytes e w l = dataBytes (nested e t) w l := by
  unfold dataBytes
  refine congrArg (fun pred => List.filter pred _) (funext fun q => ?_)
  by_cases sk : stack e q
  · simp [sk,(h.stackEq ha q).mpr sk]
  · simp only [sk,mt (h.stackEq ha q).mp sk,decide_false]
    rfl

theorem safe {l : List (Cpu × Instr)} (he : Entry m a)
    (acc : accessList l = fullAcc a)
    (w : Bool) (q : Val) (hq : q ∈ dataBytes e w l) :
    if w then Writable a q else Readable a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  rw [acc] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inr (Or.inl (within_of_add he.epochFit (List.mem_range.mp hj)))
  · obtain rfl := List.mem_singleton.mp hx
    exact he.forkReadable (within_of_add he.forkFit (List.mem_range.mp hj))

end Lantern.X86_64.GetDomain
