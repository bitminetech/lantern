import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.RunSize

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




theorem runRange (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 72) (g : Lantern.Reference.ComputeCommittee.Good m a)
    (n : s.regs.get .r8 = addr (len m a)) (mul : s.regs.get .rax = addr (product m a))
    (zero : s.regs.get .rdx = 0) (ct : s.regs.get .rcx = addr (u64At m a.count)) :
    ∃ f log, Done e m a s f log (afterDivide e m a) (40+iterationBound a*width m a) := by
  obtain ⟨_,b,d,n1,first,last⟩ := divide ha h g n mul zero ct
  obtain ⟨_,r,w0,r1⟩ := test95 ha b g first last
  have pre := (d.empty a 8 le_rfl).join (w0.empty a 2 le_rfl)
  unfold afterDivide
  by_cases same : start m a = stop m a
  · rw [ite_eq_right (not_not.mpr same)] at r
    simp only [ite_eq_left same]
    obtain ⟨_,_,tail⟩ := runSize he ha r (validRange g (.inl same))
      (by rw [r1];exact first) (by rw [r1];exact last)
    exact ⟨_,_,(pre.finish tail).relax (by omega)⟩
  rw [ite_eq_left same] at r
  simp only [ite_eq_right same,afterRange]
  obtain ⟨_,s,w1,r2⟩ := test100 ha r g (by rw [r1];exact n1) (by rw [r1];exact last)
  by_cases bad : len m a < stop m a
  · rw [ite_eq_right (Nat.not_le_of_lt bad)] at s
    simp only [ite_eq_left bad]
    have err := outOfRange g same bad
    obtain ⟨_,_,tail⟩ := close5 he ha s err
    exact ⟨_,_,(pre.finish ((w1.empty a 2 le_rfl).finish tail)).relax (by omega)⟩
  · rw [ite_eq_left (Nat.le_of_not_lt bad)] at s
    simp only [ite_eq_right bad]
    obtain ⟨_,_,tail⟩ := runSize he ha s (validRange g (.inr (Nat.le_of_not_lt bad)))
      (by rw [r2,r1];exact first) (by rw [r2,r1];exact last)
    exact ⟨_,_,(pre.finish ((w1.empty a 2 le_rfl).finish tail)).relax (by omega)⟩

end Lantern.X86_64.ComputeCommittee
