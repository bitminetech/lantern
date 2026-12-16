import LanternProofs.RISCV64.SeenFindKey.Compare

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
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

def compareLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : Addr) :=
  quiet e 76 :: quiet e 80 :: (pairLog e m a h 82 0 ++
    if same m a h 0 then pairLog e m a h 94 8 ++
      if same m a h 8 then pairLog e m a h 106 16 ++
        if same m a h 16 then pairLog e m a h 118 24 else []
      else []
    else [])

theorem compareRun (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e a m (slot m a h) 76 u s) (p : s.reg 5 = addr (pos m a h)) :
    ∃ w t, Row e a m (slot m a h) (if candidate m a h = query m a then 138 else 130) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (compareLog e m a h ++ l) := by
  obtain ⟨u82,s82,h82,p82,f76⟩ := follow hn b p
  simp only [compareLog,candidate_eq]
  obtain ⟨u94,s94,h94,p94,f82⟩ := checkWord82 he ha hn h82 p82
  by_cases e0 : same m a h 0
  case neg =>
    simp only [e0,false_and,↓reduceIte] at h94 ⊢
    exact ⟨u94,s94,h94,fun _ walk => f76 _ (f82 _ (walk))⟩
  simp only [e0,true_and,↓reduceIte] at h94 ⊢
  obtain ⟨u106,s106,h106,p106,f94⟩ := checkWord94 he ha hn h94 p94
  by_cases e1 : same m a h 8
  case neg =>
    simp only [e1,false_and,↓reduceIte] at h106 ⊢
    exact ⟨u106,s106,h106,fun _ walk => f76 _ (f82 _ (f94 _ (walk)))⟩
  simp only [e1,true_and,↓reduceIte] at h106 ⊢
  obtain ⟨u118,s118,h118,p118,f106⟩ := checkWord106 he ha hn h106 p106
  by_cases e2 : same m a h 16
  case neg =>
    simp only [e2,false_and,↓reduceIte] at h118 ⊢
    exact ⟨u118,s118,h118,fun _ walk => f76 _ (f82 _ (f94 _ (f106 _ (walk))))⟩
  simp only [e2,true_and,↓reduceIte] at h118 ⊢
  obtain ⟨u130,s130,h130,p130,f118⟩ := checkWord118 he ha hn h118 p118
  exact ⟨u130,s130,h130,fun _ walk => f76 _ (f82 _ (f94 _ (f106 _ (f118 _ (walk)))))⟩

end Lantern.Proofs.RISCV64.SeenFindKey
