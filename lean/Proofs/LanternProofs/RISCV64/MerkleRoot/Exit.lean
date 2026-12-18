import LanternProofs.RISCV64.MerkleRoot.Pop
import LanternProofs.RISCV64.MerkleRoot.Output

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
variable {idx cur : Nat} {value : Reference.MerkleRoot.Root}

def passEvents (e : Env) (a : Args) (p idx n cur : Nat) (l : List Event) :=
  prepareEvents e a p idx n cur ++ (setupEvents e ++ l)

inductive History (e : Env) (a : Args) : Nat → Nat → Nat → Nat → List Event → Prop
  | stop {u : SailMachine} {s : CPU} {f : Final} {l : List Event} {p idx cur : Nat}
      (x : Source e a (lptr 0 idx cur p)) (y : Source e a (rptr a (low e+128) 0 idx cur p))
      (hash : HashRun e u s f l) :
      History e a p idx 0 cur (passEvents e a p idx 0 cur l ++ postEvents e a)
  | more {u : SailMachine} {s : CPU} {f : Final} {l : List Event} {p idx n cur : Nat} {tail : List Event}
      (x : Source e a (lptr (n+1) idx cur p)) (y : Source e a (rptr a (low e+128) (n+1) idx cur p))
      (hash : HashRun e u s f l) (rest : History e a (p+32) (idx/2) n (low e+96) tail) :
      History e a p idx (n+1) cur ((passEvents e a p idx (n+1) cur l ++ advanceEvents e) ++ tail)

theorem runLoop (he : Entry m a) (ha : admitted e m a) (h : Loop e m a u s p idx n cur value) :
    ∃ (f : Final) (l : List Event), Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu l ∧
      History e a p idx n cur l ∧ Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.reg 10 = 0 ∧
      rootAt f.cpu.mem a.out = EthLib.Consensus.DepositMerkleTree.hashPair
        (ascend m p (a.z p) idx value n) (countBytes a.position) ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q := by
  induction n generalizing p idx cur value u s with
  | zero =>
    obtain ⟨v,t,prep,path⟩ := prepare he ha h
    obtain ⟨w,r,g,l,hash,resume,call⟩ := hashStep ha prep
    obtain ⟨f,walk,ret,ra,z,output,frame⟩ := done he ha resume
    exact ⟨f,_,(path.join call).1 walk,.stop (h.sources he).1 (h.sources he).2 hash,ret,ra,z,output,frame⟩
  | succ n ih =>
    obtain ⟨v,t,prep,path⟩ := prepare he ha h
    obtain ⟨w,r,g,l,hash,resume,call⟩ := hashStep ha prep
    obtain ⟨v',t',next,after⟩ := advance he resume h.idxFit h.even h.range
    obtain ⟨f,tail,walk,history,ret,ra,z,output,frame⟩ := ih next
    rw [zNext h.range.1] at output
    exact ⟨f,_,((path.join call).join after).1 walk,.more (h.sources he).1 (h.sources he).2 hash history,
      ret,ra,z,output,frame⟩

end Lantern.Proofs.RISCV64.MerkleRoot
