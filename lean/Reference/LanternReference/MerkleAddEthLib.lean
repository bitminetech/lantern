import LanternReference.MerkleAdd
import EthLib.Cryptography.Merkle.Tree

/-!
The portable frontier holds 40 roots, including inactive branches. EthLib's
generic Merkle climb has no depth restriction. This adapter supplies the
siblings below the first level that can hold the appended root.
-/

namespace Lantern.Reference.MerkleAdd

open EthLib.Cryptography.Merkle (climb ordered Position)
open EthLib.Consensus.DepositMerkleTree (hashPair)

/-- Left siblings consumed by one append, ordered from the leaf upward. -/
def carrySiblings (branch : Vector Root MERKLE_DEPTH) (level : Nat) : Nat → Nat → List Root
  | 0, _ => []
  | rem + 1, size =>
    if h : level < MERKLE_DEPTH then
      if size % 2 = 1 then []
      else branch[level] :: carrySiblings branch (level + 1) rem (size / 2)
    else []

/-- Climb through left siblings in the generic EthLib Merkle tree. The carry starts
in the right child at each visited level, so these low bits of the index are set. -/
def carryRoot (level : Nat) (node : Root) (siblings : List Root) : Root :=
  (climb (m := Id) (fun _ => hashPair) ⟨level, 2 ^ siblings.length - 1⟩ node siblings).run

private def writeBranch (branch : Vector Root MERKLE_DEPTH) (index : Nat) (node : Root) :
    Vector Root MERKLE_DEPTH :=
  if h : index < MERKLE_DEPTH then branch.set index node h else branch

private def placeCarry (branch : Vector Root MERKLE_DEPTH) (level rem : Nat) (node : Root)
    (siblings : List Root) : Vector Root MERKLE_DEPTH :=
  if siblings.length < rem then
    writeBranch branch (level + siblings.length) (carryRoot level node siblings)
  else branch

/-- Update the flat frontier from an EthLib climb. If the carry exhausts the levels,
the old branch table survives and only the count changes under the Lantern ABI. -/
def climbWithEthLib (branch : Vector Root MERKLE_DEPTH) (level rem size : Nat) (node : Root) :
    Vector Root MERKLE_DEPTH :=
  placeCarry branch level rem node (carrySiblings branch level rem size)

private theorem carryRoot_cons (level : Nat) (node sibling : Root) (siblings : List Root) :
    carryRoot level node (sibling :: siblings) =
      carryRoot (level + 1) (hashPair sibling node) siblings := by
  have hp : 0 < 2 ^ siblings.length := Nat.two_pow_pos _
  have hi : (2 ^ (siblings.length + 1) - 1) % 2 = 1 := by
    rw [Nat.pow_succ]
    omega
  have hd : (2 ^ (siblings.length + 1) - 1) / 2 = 2 ^ siblings.length - 1 := by
    rw [Nat.pow_succ]
    omega
  simp [carryRoot, climb, ordered, Position.isLeft, hi, Position.parent, hd] <;> rfl

/-- The byte-level reference agrees with the EthLib adapter across all 40 levels,
including an exhausted carry and a count that wraps at 64 bits. -/
theorem climbLoop_eq_ethLib (branch : Vector Root MERKLE_DEPTH) (level rem size : Nat)
    (node : Root) : climbLoop branch level rem size node =
      climbWithEthLib branch level rem size node := by
  induction rem generalizing level size node with
  | zero =>
    simp [climbLoop, climbWithEthLib, carrySiblings, placeCarry]
  | succ rem ih =>
    by_cases hLevel : level < MERKLE_DEPTH
    · by_cases hOdd : size % 2 = 1
      · simp [climbLoop, climbWithEthLib, carrySiblings, placeCarry, writeBranch,
          carryRoot, climb, hLevel, hOdd]
      · rw [climbLoop_step_even _ _ _ _ _ hLevel (by omega), ih]
        let siblings := carrySiblings branch (level + 1) rem (size / 2)
        have hSiblings : carrySiblings branch level (rem + 1) size =
            branch[level] :: siblings := by
          simp [carrySiblings, hLevel, hOdd, siblings]
        unfold climbWithEthLib
        rw [hSiblings]
        change placeCarry branch (level + 1) rem (hashPair branch[level] node) siblings = _
        simp only [placeCarry, List.length_cons, carryRoot_cons, Nat.add_lt_add_iff_right]
        rw [show level + (siblings.length + 1) = level + 1 + siblings.length by omega]
    · simp [climbLoop, climbWithEthLib, carrySiblings, placeCarry, writeBranch, hLevel]

theorem expectedBranch_eq_ethLib (memory : Lantern.Reference.Memory) (tree leaf : Nat) :
    expectedBranch memory tree leaf =
      climbWithEthLib (readBranch memory tree) 0 MERKLE_DEPTH
        (expectedSize memory tree) (rootAt memory leaf) :=
  climbLoop_eq_ethLib _ _ _ _ _

end Lantern.Reference.MerkleAdd
