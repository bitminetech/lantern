import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Loop

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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


def guard1 (e : Env) (a : Args) := (prefixEvents e a ++ [quiet e 76,quiet e 80]) ++ checkWorkLog e a
def guard2 (e : Env) (a : Args) := guard1 e a ++ checkOutLog e a
def startLog (e : Env) (a : Args) := guard2 e a ++ metadata e a
def lead (e : Env) (a : Args) (n : Nat) :=
  startLog e a ++ [quiet e 132,quiet e 136,quiet e 140] ++ identityLog e a n ++ seedEvents e a
def ending (e : Env) := [quiet e 204,quiet e 208] ++ doneEvents e

def trace (e : Env) (a : Args) (n : Nat) (seed : Seed) (l : List Event) : Prop :=
  if 2^40 < n then l = prefixEvents e a ++ rejectBadEvents e
  else if a.workBytes < 8+32*buckets n then l = guard1 e a ++ rejectShortEvents e
  else if a.outBytes < 24+8*n then l = guard2 e a ++ rejectShortEvents e
  else if n = 0 then l = startLog e a ++ doneEvents e
  else ∃ tail, History e a seed n (rounds a.preset) tail ∧ l = (lead e a n ++ tail) ++ ending e

abbrev Run (e : Env) (f : Final) (l : List Event) :=
  Walk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu l

theorem runAll (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Run e f l ∧ Completed e m a f ∧ trace e a (total m a) (seedAt m a.seed) l := by
  obtain ⟨_,_,h,path⟩ := before he ha
  unfold trace
  by_cases bad : 2^40 < total m a
  · simp only [ite_eq_left bad] at h ⊢
    obtain ⟨f,run,res⟩ := rejectBad he ha h (by omega)
    exact ⟨_,_,path.1 run,res,rfl⟩
  have lim := Nat.le_of_not_gt bad
  simp only [ite_eq_right bad] at h ⊢
  obtain ⟨_,_,h1,p1,bc⟩ := countBuckets h lim
  obtain ⟨_,_,h2,p2,c⟩ := checkWork he ha h1 lim bc
  have pre := (path.join p1).join p2
  by_cases short : a.workBytes < 8+32*buckets (total m a)
  · simp only [ite_eq_left short] at h2 ⊢
    obtain ⟨f,run,res⟩ := rejectShort he ha h2 ⟨lim,fun z => short.not_ge z.1⟩
    exact ⟨_,_,pre.1 run,res,rfl⟩
  simp only [ite_eq_right short] at h2 ⊢
  obtain ⟨_,_,h3,p3,c3⟩ := checkOut he ha h2 lim c
  have long := pre.join p3
  by_cases size : a.outBytes < 24+8*total m a
  · simp only [ite_eq_left size] at h3 ⊢
    obtain ⟨f,run,res⟩ := rejectShort he ha h3 ⟨lim,fun z => size.not_ge z.2⟩
    exact ⟨_,_,long.1 run,res,rfl⟩
  simp only [ite_eq_right size] at h3 ⊢
  have layout : Layout m a (total m a) := ⟨he,rfl,lim,by unfold Enough;omega⟩
  obtain ⟨_,_,h4,p4,out,ct,src,work,ptr,c4⟩ := writeHeaders layout ha h3 c3
  have init := long.join p4
  by_cases zero : total m a = 0
  · simp only [ite_eq_left zero] at h4 ⊢
    obtain ⟨f,run,res⟩ := complete layout ha h4 out (by intro i hi;omega)
    exact ⟨_,_,init.1 run,res,rfl⟩
  simp only [ite_eq_right zero] at h4 ⊢
  have pos : 0 < total m a := by omega
  obtain ⟨_,_,h5,p5,base,ix,loc⟩ := prepare h4 out ct src work ptr c4
  obtain ⟨_,_,h6,p6,prepared,_,_,data⟩ := initLoop layout ha h5 base pos ix loc (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at h6
  obtain ⟨_,_,h7,p7,arr⟩ := beginRounds layout ha h6 prepared data
  obtain ⟨_,_,tail,h8,p8,hist,final⟩ := repeatRounds layout ha pos h7 arr (Nat.le_refl _)
  obtain ⟨_,_,h9,m9,p9⟩ := testRounds h8 (Nat.le_refl _)
  rw [ite_eq_left (Nat.le_refl _)] at h9
  obtain ⟨f,run,res⟩ := complete layout ha h9.toReady h9.toOutput (by rw [m9];exact final)
  exact ⟨_,_,((((init.join p5).join p6).join p7).join p8).1 (p9.1 run),res,_,hist,rfl⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
