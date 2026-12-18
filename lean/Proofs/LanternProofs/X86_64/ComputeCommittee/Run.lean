import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.RunRange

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




theorem prefixSafe (he : Entry m a) (ha : admitted e m a) :
    ∀ z ∈ prefixAcc e a, Safe e a z := by
  intro z hz
  simp only [prefixAcc,savedAcc,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha true 120 (by decide)
  · exact sk ha true 112 (by decide)
  · exact sk ha true 104 (by decide)
  · exact sk ha true 96 (by decide)
  · exact sk ha true 88 (by decide)
  · exact sk ha true 80 (by decide)

  · exact readPerm he.inputCount (fun _ => he.inputRead)
  · exact sk ha true 40 (by decide)
  · exact readPerm he.indexFit (fun _ z => .inr (.inr (.inl z)))
  · exact readPerm he.countFit (fun _ z => .inr (.inr (.inr (.inl z))))

theorem execute (he : Entry m a) (ha : admitted e m a) :
    ∃ f log, Done e m a e.cpu f log (expected e m a) (stepBound m a) := by
  obtain ⟨_,b,w,n,ix,ct⟩ := before he ha
  obtain ⟨_,p,w1,r1⟩ := checkCount ha b ct
  have pre := (w.flow a (prefixSafe he ha) 14 le_rfl).join (w1.empty a 2 le_rfl)
  change ∃ f log, Done e m a e.cpu f log _ (100 + iterationBound a*width m a)
  unfold expected
  by_cases bad : u64At m a.count = 0
  · rw [ite_eq_right (not_not.mpr bad)] at p
    simp only [ite_eq_left bad]
    obtain ⟨_,_,tail⟩ := close5 he ha p (noCount bad)
    exact ⟨_,_,(pre.finish tail).relax (by omega)⟩
  rw [ite_eq_left bad] at p
  simp only [ite_eq_right bad,afterCount]
  obtain ⟨_,q,w2,nx,reg8,r2⟩ := checkIndex ha p (by rw [r1];exact ix) (by rw [r1];exact n)
  by_cases fail : ¬next m a < 2^64
  · rw [ite_eq_right fail] at q
    simp only [ite_eq_right fail]
    obtain ⟨_,_,tail⟩ := close4 he ha q (overflow bad (fun ok => fail ok.1))
    exact ⟨_,_,(pre.finish ((w2.empty a 3 le_rfl).finish tail)).relax (by omega)⟩

  have fit := not_not.mp fail
  rw [ite_eq_left fit] at q
  simp only [ite_eq_left fit,afterIndex]
  obtain ⟨_,r,w3,mul,r3⟩ := checkProduct ha q
    (by rw [r2 _ (by decide) (by decide),r1];exact n) nx fit
  by_cases over : ¬product m a < 2^64
  · rw [ite_eq_right over] at r
    simp only [ite_eq_right over]
    obtain ⟨_,_,tail⟩ := close4 he ha r (overflow bad (fun ok => over ok.2))
    exact ⟨_,_,(pre.finish ((w2.empty a 3 le_rfl).finish ((w3.empty a 3 le_rfl).finish tail))).relax (by omega)⟩
  have fits := not_not.mp over
  rw [ite_eq_left fits] at r
  simp only [ite_eq_left fits]

  obtain ⟨_,_,tail⟩ := runRange he ha r ⟨bad,fit,fits⟩ ((r3 _ (by decide) (by decide)).trans reg8)
    (mul fits).1 (mul fits).2 (by rw [r3 _ (by decide) (by decide),r2 _ (by decide) (by decide),r1];exact ct)
  exact ⟨_,_,(pre.finish ((w2.empty a 3 le_rfl).finish ((w3.empty a 3 le_rfl).finish tail))).relax (by omega)⟩

end Lantern.X86_64.ComputeCommittee
