import LanternProofs.X86_64.SeenSuperset.Pairs

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def compareLog (e : Env) (m : Memory) (a : Args) (n : Nat) :=
  pairLog20 e ++
    (if same m a n 0 (a.selector+0) then pairLog28 e ++
    (if same m a n 40 (a.selector+8) then pairLog38 e ++
    (if same m a n 48 (a.selector+16) then pairLog48 e ++
    (if same m a n 56 (a.selector+24) then pairLog58 e ++
    (if same m a n 8 (a.root+0) then pairLog67 e ++
    (if same m a n 16 (a.root+8) then pairLog77 e ++
    (if same m a n 24 (a.root+16) then pairLog87 e else []) else []) else []) else []) else []) else []) else [])
def compareData (m : Memory) (a : Args) (n : Nat) :=
  pairData m a n 0 (a.selector+0) ++
    (if same m a n 0 (a.selector+0) then pairData m a n 40 (a.selector+8) ++
    (if same m a n 40 (a.selector+8) then pairData m a n 48 (a.selector+16) ++
    (if same m a n 48 (a.selector+16) then pairData m a n 56 (a.selector+24) ++
    (if same m a n 56 (a.selector+24) then pairData m a n 8 (a.root+0) ++
    (if same m a n 8 (a.root+0) then pairData m a n 16 (a.root+8) ++
    (if same m a n 16 (a.root+8) then pairData m a n 24 (a.root+16) ++
    (if same m a n 24 (a.root+16) then pairData m a n 32 (a.root+24) else []) else []) else []) else []) else []) else []) else [])

attribute [local irreducible] u64At readLE same in
theorem compareRun (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (h20 : Row e a m n s 20) :
    ∃ t, Row e a m n t (if Matches m a n then 97 else 136) ∧
      Path e m a s t (compareLog e m a n) (compareData m a n) := by
  simp only [compareLog,compareData,match_iff,Nat.add_zero]
  obtain ⟨s28,h28,f20⟩ := checkWord20 he ha hn h20
  by_cases e0 : same m a n 0 (a.selector)
  case neg =>
    simp only [Nat.add_zero,e0,false_and,↓reduceIte] at h28 ⊢
    exact ⟨s28,h28,fun _ _ walk => f20 _ _ (walk)⟩
  simp only [Nat.add_zero,e0,true_and,↓reduceIte] at h28 ⊢
  obtain ⟨s38,h38,f28⟩ := checkWord28 he ha hn h28
  by_cases e1 : same m a n 40 (a.selector+8)
  case neg =>
    simp only [Nat.add_zero,e1,false_and,↓reduceIte] at h38 ⊢
    exact ⟨s38,h38,fun _ _ walk => f20 _ _ (f28 _ _ (walk))⟩
  simp only [Nat.add_zero,e1,true_and,↓reduceIte] at h38 ⊢
  obtain ⟨s48,h48,f38⟩ := checkWord38 he ha hn h38
  by_cases e2 : same m a n 48 (a.selector+16)
  case neg =>
    simp only [Nat.add_zero,e2,false_and,↓reduceIte] at h48 ⊢
    exact ⟨s48,h48,fun _ _ walk => f20 _ _ (f28 _ _ (f38 _ _ (walk)))⟩
  simp only [Nat.add_zero,e2,true_and,↓reduceIte] at h48 ⊢
  obtain ⟨s58,h58,f48⟩ := checkWord48 he ha hn h48
  by_cases e3 : same m a n 56 (a.selector+24)
  case neg =>
    simp only [Nat.add_zero,e3,false_and,↓reduceIte] at h58 ⊢
    exact ⟨s58,h58,fun _ _ walk => f20 _ _ (f28 _ _ (f38 _ _ (f48 _ _ (walk))))⟩
  simp only [Nat.add_zero,e3,true_and,↓reduceIte] at h58 ⊢
  obtain ⟨s67,h67,f58⟩ := checkWord58 he ha hn h58
  by_cases e4 : same m a n 8 (a.root)
  case neg =>
    simp only [Nat.add_zero,e4,false_and,↓reduceIte] at h67 ⊢
    exact ⟨s67,h67,fun _ _ walk => f20 _ _ (f28 _ _ (f38 _ _ (f48 _ _ (f58 _ _ (walk)))))⟩
  simp only [Nat.add_zero,e4,true_and,↓reduceIte] at h67 ⊢
  obtain ⟨s77,h77,f67⟩ := checkWord67 he ha hn h67
  by_cases e5 : same m a n 16 (a.root+8)
  case neg =>
    simp only [Nat.add_zero,e5,false_and,↓reduceIte] at h77 ⊢
    exact ⟨s77,h77,fun _ _ walk => f20 _ _ (f28 _ _ (f38 _ _ (f48 _ _ (f58 _ _ (f67 _ _ (walk))))))⟩
  simp only [Nat.add_zero,e5,true_and,↓reduceIte] at h77 ⊢
  obtain ⟨s87,h87,f77⟩ := checkWord77 he ha hn h77
  by_cases e6 : same m a n 24 (a.root+16)
  case neg =>
    simp only [Nat.add_zero,e6,false_and,↓reduceIte] at h87 ⊢
    exact ⟨s87,h87,fun _ _ walk => f20 _ _ (f28 _ _ (f38 _ _ (f48 _ _ (f58 _ _ (f67 _ _ (f77 _ _ (walk)))))))⟩
  simp only [Nat.add_zero,e6,true_and,↓reduceIte] at h87 ⊢
  obtain ⟨s97,h97,f87⟩ := checkWord87 he ha hn h87
  exact ⟨s97,h97,fun _ _ walk => f20 _ _ (f28 _ _ (f38 _ _ (f48 _ _ (f58 _ _ (f67 _ _ (f77 _ _ (f87 _ _ (walk))))))))⟩

end Lantern.X86_64.SeenSuperset
