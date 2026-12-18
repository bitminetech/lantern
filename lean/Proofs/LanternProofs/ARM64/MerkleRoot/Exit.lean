import LanternProofs.ARM64.MerkleRoot.Pop
import LanternProofs.ARM64.MerkleRoot.Publish

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {cur idx : Nat} {v : Reference.MerkleRoot.Root}

def passEvents (e : Env) (a : Args) (p idx n cur : Nat) (l : List Event) :=
  prepareEvents e a p idx n cur ++ (setupEvents e ++ l)

inductive History (e : Env) (a : Args) : Nat → Nat → Nat → Nat → List Event → Prop
  | stop {s t : State} {l : List Event} {p idx cur : Nat}
      (x : Source e a (lptr 0 idx cur p)) (y : Source e a (rptr a (low e+224) 0 idx cur p))
      (hash : HashRun e s t l) :
      History e a p idx 0 cur (passEvents e a p idx 0 cur l ++ postEvents e a)
  | more {s t : State} {l : List Event} {p idx n cur : Nat} {tail : List Event}
      (x : Source e a (lptr (n+1) idx cur p)) (y : Source e a (rptr a (low e+224) (n+1) idx cur p))
      (hash : HashRun e s t l) (rest : History e a (p+32) (idx/2) n (low e+192) tail) :
      History e a p idx (n+1) cur ((passEvents e a p idx (n+1) cur l ++ advanceEvents e) ++ tail)

theorem runLoop (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx n cur v) :
    ∃ f l, Walk e s f l ∧ History e a p idx n cur l ∧ machine.returned e f ∧ get f 0 = 0 ∧
      rootAt f.mem.read8 a.out = EthLib.Consensus.DepositMerkleTree.hashPair
        (ascend m p (a.z p) idx v n) (countBytes a.position) ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q := by
  induction n generalizing p idx cur v s with
  | zero =>
    obtain ⟨u,prep,path⟩ := prepare he ha h
    obtain ⟨b,c,l,hash,resume,call⟩ := hashStep ha prep
    obtain ⟨f,w,ret,z,output,frame⟩ := complete he ha resume
    exact ⟨f,_,(path.join call) w,.stop (h.sources he).1 (h.sources he).2 hash,ret,z,output,frame⟩
  | succ n ih =>
    obtain ⟨u,prep,path⟩ := prepare he ha h
    obtain ⟨b,c,l,hash,resume,call⟩ := hashStep ha prep
    obtain ⟨d,next,after⟩ := advance he ha resume h.idxFit h.range
    obtain ⟨f,tail,w,history,ret,z,output,frame⟩ := ih next
    rw [zNext h.range.1] at output
    exact ⟨f,_,((path.join call).join after) w,.more (h.sources he).1 (h.sources he).2 hash history,
      ret,z,output,frame⟩

end Lantern.ARM64.MerkleRoot
