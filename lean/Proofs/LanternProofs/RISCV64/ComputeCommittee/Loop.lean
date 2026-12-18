import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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


def testEvents (e : Env) := [quiet e 156]
def beforeChild (e : Env) := testEvents e ++ setupEvents e
def afterChild (e : Env) (a : Args) (j x : Nat) :=
  [quiet e 192] ++ loadEvents e a x ++ writeEvents e a j
def pass (e : Env) (m : Reference.Memory) (a : Args) (j : Nat) (log : List Event) :=
  beforeChild e ++ log ++ afterChild e a j (selected m a j)

inductive History (e : Env) (m : Reference.Memory) (a : Args) : Nat → List Event → Prop
  | start : History e m a 0 []
  | step {v : SailMachine} {t : CPU} {l tail : List Event} {j : Nat}
      (prior : History e m a j tail) (childTrace : ChildTrace e a m j v t l) :
      History e m a (j+1) (tail ++ pass e m a j l)

theorem repeatLoop (l : Layout m a) (ha : admitted e m a) (h : Loop e m a u s 156 0)
    (hj : j ≤ width m a) :
    ∃ v t log, Loop e m a v t 156 j ∧ Segment e u s v t log ∧ History e m a j log := by
  induction j with
  | zero => exact ⟨u,s,[],h,⟨fun _ _ _ w => w,.refl _⟩,.start⟩
  | succ j ih =>
    have hi : j < width m a := hj
    obtain ⟨_, _,_,p,seg,hist⟩ := ih hi.le
    obtain ⟨_, _,b,w1⟩ := checkLoop l hi.le p
    rw [ite_eq_right hi.ne] at b
    obtain ⟨_, _,f,log,r,ok,ix,w2,tr⟩ := shuffle l hi ha b
    obtain ⟨_, _,q,val,w3⟩ := checked r ok ix
    obtain ⟨_, _,read,member,w4⟩ := loadMember l hi ha q val
    obtain ⟨_, _,final,w5⟩ := publishMember l hi ha read member
    have path := (w1.join w2).join ((w3.join w4).join w5)
    exact ⟨_, _,_,final,seg.join path,.step hist tr⟩

theorem members (l : Layout m a) (ha : admitted e m a) (h : Loop e m a u s 156 0) :
    ∃ v t log, Loop e m a v t 228 (width m a) ∧ Segment e u s v t (log++testEvents e) ∧
      History e m a (width m a) log := by
  obtain ⟨_, _,_,p,seg,hist⟩ := repeatLoop l ha h le_rfl
  obtain ⟨_, _,b,w⟩ := checkLoop l le_rfl p
  rw [ite_eq_left rfl] at b
  exact ⟨_, _,_,b,seg.join w,hist⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
