import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.RunRange

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



theorem execute (he : Entry m a) (ha : admitted e m a) :
    ∃ f log, Walk e e.state f (expected e m a log) ∧ Completed e m a f ∧
      (Layout m a → History e m a (width m a) log) := by
  obtain ⟨_,b,w,n,ix,ct⟩ := before he ha
  obtain ⟨_,p,w1,r1⟩ := checkCount ha b ct
  have pre := w.join w1
  unfold expected
  by_cases bad : u64At m a.count = 0
  · rw [ite_eq_left bad] at p
    simp only [ite_eq_left bad]
    obtain ⟨_,tail,done⟩ := close5 he ha p (noCount bad)
    exact ⟨_,[],pre tail,done,fun l => (l.valid.1 bad).elim⟩
  rw [ite_eq_right bad] at p
  simp only [ite_eq_right bad,afterCount]
  obtain ⟨_,q,w2,nx,r2⟩ := checkIndex ha p ((r1 _).trans ix)
  by_cases fail : ¬next m a < 2^64
  · rw [ite_eq_left fail] at q
    simp only [ite_eq_right fail]
    obtain ⟨_,tail,done⟩ := close4 he ha q (overflow bad (fun ok => fail ok.1))
    exact ⟨_,[],pre (w2 tail),done,fun l => (fail l.valid.2.1.1).elim⟩

  have fit := not_not.mp fail
  rw [ite_eq_right fail] at q
  simp only [ite_eq_left fit,afterIndex]
  obtain ⟨_,r,w3,r3⟩ := checkProduct ha q
    ((r2 _ (by decide) (by decide)).trans ((r1 _).trans n)) nx fit
  by_cases over : ¬product m a < 2^64
  · rw [ite_eq_left over] at r
    simp only [ite_eq_right over]
    obtain ⟨_,tail,done⟩ := close4 he ha r (overflow bad (fun ok => over ok.2))
    exact ⟨_,[],pre (w2 (w3 tail)),done,fun l => (over l.valid.2.1.2).elim⟩
  have fits := not_not.mp over
  rw [ite_eq_right over] at r
  simp only [ite_eq_left fits]
  obtain ⟨_,log,tail,done,hist⟩ := runRange he ha r ⟨bad,fit,fits⟩
    ((r3 _ (by decide) (by decide)).trans ((r2 _ (by decide) (by decide)).trans ((r1 _).trans n)))
    ((r3 _ (by decide) (by decide)).trans nx)
    ((r3 _ (by decide) (by decide)).trans ((r2 _ (by decide) (by decide)).trans ((r1 _).trans ct)))
  exact ⟨_,log,pre (w2 (w3 tail)),done,hist⟩

end Lantern.ARM64.ComputeCommittee
