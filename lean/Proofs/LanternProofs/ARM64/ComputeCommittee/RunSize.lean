import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Exit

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



def afterSize (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  (sizeLog e a) ++ (if 24+8*width m a ≤ a.outBytes then metadata e a ++ ((log ++ testEvents e) ++ exit0 e) else exit1 e)
def afterRange (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ([ev e 25,ev e 26]) ++ (if len m a < stop m a then exit5 e else afterSize e m a log)
def afterDivide (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  (([ev e 19,ev e 20,ev e 21,ev e 22]) ++ ([ev e 23,ev e 24])) ++ (if start m a = stop m a then afterSize e m a log else afterRange e m a log)
def afterIndex (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ([ev e 17,ev e 18]) ++ (if product m a < 2^64 then afterDivide e m a log else exit4 e)
def afterCount (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ([ev e 15,ev e 16]) ++ (if next m a < 2^64 then afterIndex e m a log else exit4 e)
def expected (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ((opening e a) ++ ([ev e 14])) ++ (if u64At m a.count = 0 then exit5 e else afterCount e m a log)

def trace (e : Env) (m : Reference.Memory) (a : Args) (es : List Event) :=
  ∃ log, (Layout m a → History e m a (width m a) log) ∧ es = expected e m a log

theorem runSize (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 27) (valid : Valid m a)
    (st : get s 21 = addr (start m a)) (en : get s 22 = addr (stop m a)) :
    ∃ f log, Walk e s f (afterSize e m a log) ∧ Completed e m a f ∧
      (Layout m a → History e m a (width m a) log) := by
  obtain ⟨_,b,w,first,last,sz⟩ := space he ha h valid st en
  unfold afterSize
  by_cases cap : 24+8*width m a ≤ a.outBytes
  · rw [ite_eq_left cap] at b
    simp only [ite_eq_left cap]
    have l : Layout m a := ⟨he,valid,cap⟩
    obtain ⟨_,p,head⟩ := writeHeaders l ha b first last sz
    obtain ⟨_,log,r,loop,hist⟩ := members l ha p
    obtain ⟨_,tail,done⟩ := close0 l ha r
    exact ⟨_,log,w (head (loop tail)),done,fun _ => hist⟩
  · rw [ite_eq_right cap] at b
    simp only [ite_eq_right cap]
    obtain ⟨_,tail,done⟩ := close1 he ha b (.inr ⟨valid,cap,rfl⟩)
    exact ⟨_,[],w tail,done,fun l => (cap l.enough).elim⟩

end Lantern.ARM64.ComputeCommittee
