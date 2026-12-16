import LanternProofs.RISCV64.SeenSuperset.Compare

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

def compareLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  pairLog e m a n 14 0 (a.selector+0) ++
    (if same m a n 0 (a.selector+0) then pairLog e m a n 26 40 (a.selector+8) ++
    (if same m a n 40 (a.selector+8) then pairLog e m a n 38 48 (a.selector+16) ++
    (if same m a n 48 (a.selector+16) then pairLog e m a n 50 56 (a.selector+24) ++
    (if same m a n 56 (a.selector+24) then pairLog e m a n 62 8 (a.root+0) ++
    (if same m a n 8 (a.root+0) then pairLog e m a n 74 16 (a.root+8) ++
    (if same m a n 16 (a.root+8) then pairLog e m a n 86 24 (a.root+16) ++
    (if same m a n 24 (a.root+16) then pairLog e m a n 98 32 (a.root+24) else []) else []) else []) else []) else []) else []) else [])

attribute [local irreducible] u64At readLE same in
theorem compareRun (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (h14 : Row e a m n 14 u s) :
    ∃ w t, Row e a m n (if Matches m a n then 110 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (compareLog e m a n ++ l) := by
  simp only [compareLog,match_iff,Nat.add_zero]
  obtain ⟨u26,s26,h26,f14⟩ := checkWord14 he ha hn h14
  by_cases e0 : same m a n 0 (a.selector)
  case neg =>
    simp only [Nat.add_zero,e0,false_and,↓reduceIte] at h26 ⊢
    exact ⟨u26,s26,h26,fun _ walk => f14 _ (walk)⟩
  simp only [Nat.add_zero,e0,true_and,↓reduceIte] at h26 ⊢
  obtain ⟨u38,s38,h38,f26⟩ := checkWord26 he ha hn h26
  by_cases e1 : same m a n 40 (a.selector+8)
  case neg =>
    simp only [Nat.add_zero,e1,false_and,↓reduceIte] at h38 ⊢
    exact ⟨u38,s38,h38,fun _ walk => f14 _ (f26 _ (walk))⟩
  simp only [Nat.add_zero,e1,true_and,↓reduceIte] at h38 ⊢
  obtain ⟨u50,s50,h50,f38⟩ := checkWord38 he ha hn h38
  by_cases e2 : same m a n 48 (a.selector+16)
  case neg =>
    simp only [Nat.add_zero,e2,false_and,↓reduceIte] at h50 ⊢
    exact ⟨u50,s50,h50,fun _ walk => f14 _ (f26 _ (f38 _ (walk)))⟩
  simp only [Nat.add_zero,e2,true_and,↓reduceIte] at h50 ⊢
  obtain ⟨u62,s62,h62,f50⟩ := checkWord50 he ha hn h50
  by_cases e3 : same m a n 56 (a.selector+24)
  case neg =>
    simp only [Nat.add_zero,e3,false_and,↓reduceIte] at h62 ⊢
    exact ⟨u62,s62,h62,fun _ walk => f14 _ (f26 _ (f38 _ (f50 _ (walk))))⟩
  simp only [Nat.add_zero,e3,true_and,↓reduceIte] at h62 ⊢
  obtain ⟨u74,s74,h74,f62⟩ := checkWord62 he ha hn h62
  by_cases e4 : same m a n 8 (a.root)
  case neg =>
    simp only [Nat.add_zero,e4,false_and,↓reduceIte] at h74 ⊢
    exact ⟨u74,s74,h74,fun _ walk => f14 _ (f26 _ (f38 _ (f50 _ (f62 _ (walk)))))⟩
  simp only [Nat.add_zero,e4,true_and,↓reduceIte] at h74 ⊢
  obtain ⟨u86,s86,h86,f74⟩ := checkWord74 he ha hn h74
  by_cases e5 : same m a n 16 (a.root+8)
  case neg =>
    simp only [Nat.add_zero,e5,false_and,↓reduceIte] at h86 ⊢
    exact ⟨u86,s86,h86,fun _ walk => f14 _ (f26 _ (f38 _ (f50 _ (f62 _ (f74 _ (walk))))))⟩
  simp only [Nat.add_zero,e5,true_and,↓reduceIte] at h86 ⊢
  obtain ⟨u98,s98,h98,f86⟩ := checkWord86 he ha hn h86
  by_cases e6 : same m a n 24 (a.root+16)
  case neg =>
    simp only [Nat.add_zero,e6,false_and,↓reduceIte] at h98 ⊢
    exact ⟨u98,s98,h98,fun _ walk => f14 _ (f26 _ (f38 _ (f50 _ (f62 _ (f74 _ (f86 _ (walk)))))))⟩
  simp only [Nat.add_zero,e6,true_and,↓reduceIte] at h98 ⊢
  obtain ⟨u110,s110,h110,f98⟩ := checkWord98 he ha hn h98
  exact ⟨u110,s110,h110,fun _ walk => f14 _ (f26 _ (f38 _ (f50 _ (f62 _ (f74 _ (f86 _ (f98 _ (walk))))))))⟩

end Lantern.Proofs.RISCV64.SeenSuperset
