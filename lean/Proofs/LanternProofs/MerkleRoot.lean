import LanternReference.MerkleRoot
import LanternProofs.MerkleBranchStage

namespace Lantern.Reference.MerkleRoot

open EthLib.Cryptography.Merkle
open EthLib.Consensus (DepositTreeSnapshot DepositMerkleTree)
open EthLib.Consensus.DepositMerkleTree (hashPair zeroNode countWord mixInCount)
open EthLib.Consensus.DepositTreeSnapshot (climbFinalized finalizedSiblings)
abbrev Root := Vector UInt8 32
export MerkleBranch (inside rootExt pair pairEntry pairRead pairWrite pairResult PairReady
  readWordEq sameRoot src dest Staged stageStart stageFit left right join)
variable {m b c : Memory} {a : Args} {p q n i j d : Nat}

/-- The low count bit chooses both an occupied branch or zero subtree,
and the operand order of the SSZ parent. -/
def sibling (m : Memory) (p z i : Nat) : Root :=
  if i%2 = 0 then rootAt m z else rootAt m p

def ascend (m : Memory) (p z i : Nat) (v : Root) : Nat → Root
  | 0 => v
  | n+1 => ascend m (p+32) (z+32) (i/2) (join i v (sibling m p z i)) n

def countBytes (size : Nat) : Root := EthLib.Base.ByteOrder.toLE 32 size

def digest (m : Memory) (a : Args) :=
  hashPair (ascend m (a.tree+8) a.zeros a.position (rootAt m a.zeros) a.count)
    (countBytes a.position)

theorem zeroAt (he : Entry m a) (level : Nat) (hl : level < 40) :
    rootAt m (a.zeros+32*level) = zeroNode level := by
  apply Vector.ext
  intro i hi
  have g := he.constants (32*level+i) (by omega)
  simp only [MerkleZeros.rootByte,show (32*level+i)/32 = level by omega,
      show (32*level+i)%32 = i by omega] at g
  simpa [rootAt,E1Hash2.rootAt,Nat.add_assoc] using g

def path (m : Memory) (p z i : Nat) : Nat → List Root
  | 0 => []
  | n+1 => sibling m p z i :: path m (p+32) (z+32) (i/2) n

theorem finalized (he : Entry m a) (level n p : Nat) (hl : level+n ≤ 40) :
    finalizedSiblings (pending m p a.position level n) a.position level n =
      .ok (path m p (a.zeros+32*level) (a.position >>> level) n) := by
  induction n generalizing level p with
  | zero => simp [finalizedSiblings,pending,path]
  | succ n ih =>
    have next := ih (level+1) (p+32) (by omega)
    rw [show a.zeros+32*(level+1) = a.zeros+32*level+32 by omega,
      Nat.shiftRight_add,show ∀ x : Nat, x >>> 1 = x / 2 from fun x => Nat.shiftRight_eq_div_pow x 1] at next
    have bit : a.position.testBit level = true ↔ (a.position >>> level)%2 ≠ 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.shiftRight_eq_div_pow]
      omega
    by_cases h : a.position.testBit level = true
    · simp only [pending,finalizedSiblings,h,↓reduceIte,next,path,sibling,bit.mp h]
      rfl
    · have even := Decidable.not_not.mp (mt bit.mpr h)
      simp only [pending,finalizedSiblings,h,Bool.false_eq_true,↓reduceIte,next,path,sibling,even,zeroAt he level (by omega)]
      rfl

theorem climbPath (m : Memory) (p z i level n : Nat) (v : Root) :
    (climb (m := Id) (fun _ => hashPair) ⟨level,i⟩ v (path m p z i n)).run =
      ascend m p z i v n := by
  induction n generalizing level p z i v with
  | zero => rfl
  | succ n ih =>
    rw [path,ascend,← ih (p+32) (z+32) (i/2) (level+1)]
    by_cases h : i%2 = 0 <;>
      simp only [climb,ordered,Position.isLeft,decide_eq_true_eq,Position.parent,
        join,left,right,h,↓reduceIte] <;> rfl

set_option maxHeartbeats 2400000 in
theorem countWord_eq (h : i < 2^64) : countWord i = .ok (countBytes i) := by
  have small : ¬2^EthLib.Serialization.Ssz.bitsPerChunk ≤ i := by
    change ¬2^256 ≤ i
    omega
  have len : EthLib.Serialization.Ssz.lengthWord i = .ok (EthLib.Serialization.Ssz.uintBytes 32 i) := by
    unfold EthLib.Serialization.Ssz.lengthWord
    simp only [small,↓reduceIte]
    rfl
  unfold countWord
  rw [len]
  have sz : (EthLib.Serialization.Ssz.uintBytes 32 i).size = 32 := (EthLib.Base.ByteOrder.toLE 32 i).size_toArray
  simp only [sz,↓reduceDIte]
  rfl

theorem calculate_eq (he : Entry m a) : calculate m a = .ok (digest m a) := by
  have sz : a.position < 2^64 := he.indexValue ▸ ComputeForkVersion.readLE_lt m a.tree 8
  have init : rootAt m a.zeros = zeroNode 0 := by simpa using zeroAt he 0 (by decide)
  have step := finalized he 0 a.count (a.tree+8) (by simpa using he.levels)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.shiftRight_zero] at step
  unfold calculate climbFinalized
  simp only [step,Nat.shiftRight_zero]
  change mixInCount (climb (m := Id) (fun _ => hashPair) ⟨0,a.position⟩ (zeroNode 0)
    (path m (a.tree+8) a.zeros a.position a.count)).run a.position = _
  rw [climbPath,mixInCount,countWord_eq sz,digest,init]
  rfl

end Lantern.Reference.MerkleRoot
