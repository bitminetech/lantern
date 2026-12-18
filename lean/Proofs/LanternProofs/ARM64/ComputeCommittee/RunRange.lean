import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.RunSize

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



theorem runRange (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 19) (g : Good m a)
    (n : get s 9 = addr (len m a)) (ix : get s 10 = addr (next m a)) (ct : get s 11 = addr (u64At m a.count)) :
    ∃ f log, Walk e s f (afterDivide e m a log) ∧ Completed e m a f ∧
      (Layout m a → History e m a (width m a) log) := by
  obtain ⟨_,b,d,n1,first,last⟩ := divide ha h g n ix ct
  obtain ⟨_,r,w0,r1⟩ := test23 ha b g first last
  have pre := d.join w0
  unfold afterDivide
  by_cases same : start m a = stop m a
  · rw [ite_eq_left same] at r
    simp only [ite_eq_left same]
    obtain ⟨_,log,tail,done,hist⟩ := runSize he ha r (validRange g (.inl same))
      ((r1 _).trans first) ((r1 _).trans last)
    exact ⟨_,log,pre tail,done,hist⟩
  rw [ite_eq_right same] at r
  simp only [ite_eq_right same,afterRange]
  obtain ⟨_,s,w1,r2⟩ := test25 ha r g ((r1 _).trans n1) ((r1 _).trans last)
  by_cases bad : len m a < stop m a
  · rw [ite_eq_left bad] at s
    simp only [ite_eq_left bad]
    have err := outOfRange g same bad
    obtain ⟨_,tail,done⟩ := close5 he ha s err
    exact ⟨_,[],pre (w1 tail),done,fun l => (l.valid.2.2 ⟨lt_of_le_of_ne (order m a) same,bad⟩).elim⟩
  · rw [ite_eq_right bad] at s
    simp only [ite_eq_right bad]
    obtain ⟨_,log,tail,done,hist⟩ := runSize he ha s (validRange g (.inr (Nat.le_of_not_lt bad)))
      ((r2 _).trans ((r1 _).trans first)) ((r2 _).trans ((r1 _).trans last))
    exact ⟨_,log,pre (w1 tail),done,hist⟩

end Lantern.ARM64.ComputeCommittee
