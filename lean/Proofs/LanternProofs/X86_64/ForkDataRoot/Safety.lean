import LanternProofs.X86_64.ForkDataRoot.Short
import LanternProofs.X86_64.ForkDataRoot.Tail

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem heightAppend (e : Env) (l r : List (Cpu × Instr))
    (hl : stackUse e l ≤ 528) (hr : stackUse e r ≤ 528) :
    stackUse e (l++r) ≤ 528 := by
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

theorem Transfer.data (h : Transfer e m a t) (w : Bool) (l : List (Cpu × Instr)) :
    dataBytes e w l = dataBytes (sub e t) w l := by
  unfold dataBytes
  refine congrArg (fun pred => List.filter pred _) (funext fun q => ?_)
  by_cases sk : stack e q
  · simp [sk,(h.stackEq q).mpr sk]
  · simp only [sk,mt (h.stackEq q).mp sk,decide_false]
    rfl

theorem allowed (a : Args) (x : DataAccess) (hx : x ∈ fullAcc a) :
    (∃ p, Mutable a p 8 ∧ x = wr p) ∨ (∃ p n, Inside a p n ∧ x = rd p n) := by
  simp only [fullAcc,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | refine Or.inl ⟨_,?_,rfl⟩;unfold Mutable;omega
    | refine Or.inr ⟨_,_,?_,rfl⟩;unfold Inside;omega

theorem safe {l : List (Cpu × Instr)} (he : Entry m a) (space : required ≤ a.capacity)
    (acc : accessList l = fullAcc a)
    (w : Bool) (q : Val) (hq : q ∈ dataBytes e w l) :
    if w then Writable a q else Readable a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases allowed a x (acc ▸ hx) with ⟨d,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd.wr space _ (within_of_add (hd.fits he space) (List.mem_range.mp hj))
  · exact hd.rd he _ (within_of_add (hd.fits he) (List.mem_range.mp hj))

theorem shortAccess {l : List (Cpu × Instr)} (he : Entry m a) (ha : admitted e m a)
    (acc : accessList l = testAcc a ++ [⟨false,e.cpu.regs.get .rsp,8⟩]) :
    dataBytes e true l = [] ∧ ∀ q ∈ dataBytes e false l, Readable a q := by
  have test : Inside a a.work 8 := Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  constructor
  · unfold dataBytes
    rw [acc];rfl
  · intro q hq
    unfold dataBytes at hq
    have ret := (ret_accesses_filtered e e.cpu i90 rfl (by rw [ha.2.2];decide)
      (by rw [ha.2.2];decide) rfl).1
    have acc' : accessList l = testAcc a ++ accessOf i90 e.cpu := acc
    rw [acc',List.filter_append,List.flatMap_append,List.filter_append,ret,List.append_nil] at hq
    have hh : q ∈ (rd a.work 8).addresses := by
      have h := (List.mem_filter.mp hq).1
      exact List.mem_append.mp h |>.resolve_right List.not_mem_nil
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
    exact test.rd he _ (within_of_add (test.fits he) (List.mem_range.mp hj))

end Lantern.X86_64.ForkDataRoot
