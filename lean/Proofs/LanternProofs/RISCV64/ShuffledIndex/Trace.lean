import LanternProofs.RISCV64.ShuffledIndex.Exit

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open EthLib.Consensus.Shuffle
def longGuard (e : Env) (a : Args) := prefixEvents e a ++ limitEvents e
def ending (e : Env) (a : Args) := [quiet e 116,quiet e 120] ++ outputEvents e a

def trace (e : Env) (a : Args) (x n : Nat) (seed : Seed) (l : List Event) : Prop :=
  if x < n then
    if n ≤ 2^40 then
      ∃ tail, History e a seed n x (rounds a.preset) tail ∧
        l = (longGuard e a ++ seedEvents e a) ++ tail ++ ending e a
    else l = longGuard e a ++ errorEvents e
  else l = prefixEvents e a ++ errorEvents e

abbrev Run (e : Env) (f : Final) (l : List Event) :=
  Walk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu l

theorem runAll (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Run e f l ∧ Completed e m a f ∧ trace e a (ix m a) (total m a) (seedAt m a.seed) l := by
  obtain ⟨_,_,h,path,src⟩ := before he ha
  unfold trace
  by_cases lt : ix m a < total m a
  · simp only [ite_eq_left lt]
    simp only [ite_eq_right (Nat.not_le_of_lt lt)] at h
    obtain ⟨_,_,guard,check,ptr⟩ := limit h lt
    by_cases small : total m a ≤ 2^40
    · simp only [ite_eq_left small]
      simp only [ite_eq_right (not_not.mpr small)] at guard
      have ok : Accepted m a := ⟨lt,small⟩
      obtain ⟨_,_,first,start⟩ := beginRounds he ha guard (ptr.trans src)
      obtain ⟨_,_,tail,last,loop,hist⟩ := repeatRounds ha ok first (le_refl (rounds a.preset))
      obtain ⟨_,_,out,stop⟩ := testRounds last (le_refl _)
      simp only [ite_eq_left (le_refl _)] at out
      obtain ⟨f,w,res⟩ := emit he ha out.toBase ok
      exact ⟨f,_,(((path.join check).join start).join loop).1 (stop.1 w),res,tail,hist,rfl⟩
    · simp only [ite_eq_right small]
      simp only [ite_eq_left small] at guard
      obtain ⟨f,w,res⟩ := reject he ha guard (fun z => small z.2)
      exact ⟨f,_,(path.join check).1 w,res,rfl⟩
  · simp only [ite_eq_right lt]
    simp only [ite_eq_left (Nat.le_of_not_lt lt)] at h
    obtain ⟨f,w,res⟩ := reject he ha h (fun z => lt z.1)
    exact ⟨f,_,path.1 w,res,rfl⟩

end Lantern.Proofs.RISCV64.ShuffledIndex
