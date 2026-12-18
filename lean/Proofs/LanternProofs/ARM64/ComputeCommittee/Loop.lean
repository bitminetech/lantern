import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Safe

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



variable {j : Nat}

def testEvents (e : Env) := [ev e 37,ev e 38]
def beforeChild (e : Env) := testEvents e ++ setupEvents e
def afterChild (e : Env) (a : Args) (j x : Nat) :=
  [ev e 46] ++ loadEvents e a x ++ writeEvents e a j
def pass (e : Env) (m : Reference.Memory) (a : Args) (j : Nat) (log : List Event) :=
  beforeChild e ++ log ++ afterChild e a j (selected m a j)

inductive History (e : Env) (m : Reference.Memory) (a : Args) : Nat → List Event → Prop
  | start : History e m a 0 []
  | step {t : State} {l tail : List Event} {j : Nat}
      (prior : History e m a j tail) (childTrace : ChildTrace e a m j t l) :
      History e m a (j+1) (tail ++ pass e m a j l)

theorem repeatLoop (l : Layout m a) (ha : admitted e m a) (h : Loop e m a s 37 0)
    (hj : j ≤ width m a) :
    ∃ t log, Loop e m a t 37 j ∧ Segment e s t log ∧ History e m a j log := by
  induction j with
  | zero => exact ⟨s,[],h,fun _ _ w => w,.start⟩
  | succ j ih =>
    have hi : j < width m a := hj
    obtain ⟨_,_,p,seg,hist⟩ := ih hi.le
    obtain ⟨_,b,w1⟩ := checkLoop l ha hi.le p
    rw [ite_eq_right hi.ne] at b
    obtain ⟨_,f,log,r,ok,ix,w2,tr⟩ := shuffle l hi ha b
    obtain ⟨_,q,val,w3⟩ := checked ha r ok ix
    obtain ⟨_,read,member,w4⟩ := loadMember l hi ha q val
    obtain ⟨_,final,w5⟩ := publishMember l hi ha read member
    have path := (w1.join w2).join ((w3.join w4).join w5)
    exact ⟨_,_,final,seg.join path,.step hist tr⟩

theorem members (l : Layout m a) (ha : admitted e m a) (h : Loop e m a s 37 0) :
    ∃ t log, Loop e m a t 54 (width m a) ∧ Segment e s t (log++testEvents e) ∧
      History e m a (width m a) log := by
  obtain ⟨_,_,p,seg,hist⟩ := repeatLoop l ha h le_rfl
  obtain ⟨_,b,w⟩ := checkLoop l ha le_rfl p
  rw [ite_eq_left rfl] at b
  exact ⟨_,_,b,seg.join w,hist⟩

end Lantern.ARM64.ComputeCommittee
