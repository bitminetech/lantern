import LanternReference.MerkleZeros
import LanternReference.MerkleBranch

namespace Lantern.Reference.MerkleRoot
open Lantern.Contract
open EthLib.Consensus
open EthLib.Consensus.DepositMerkleTree (zeroNode mixInCount)

structure Args where
  tree : Nat
  zeros : Nat
  depth : Nat
  out : Nat
  count : Nat
  position : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.tree, a.zeros, a.depth, a.out]

/-- The same fixed frontier is used for deposit and validator lists. Memory
extents do not come from either scalar. No frontier hash needs validation. -/
structure Entry (m : Memory) (a : Args) : Prop where
  treeFit : Fits a.tree 1288
  zerosFit : Fits a.zeros 1280
  depthFit : Fits a.depth 8
  outFit : Fits a.out 32
  treeAlign : a.tree % 8 = 0
  zerosAlign : a.zeros % 8 = 0
  depthAlign : a.depth % 8 = 0
  outAlign : a.out % 8 = 0
  outTree : Apart a.out 32 a.tree 1288
  outZeros : Apart a.out 32 a.zeros 1280
  outDepth : Apart a.out 32 a.depth 8
  depthValue : u64At m a.depth = a.count
  indexValue : u64At m a.tree = a.position
  levels : a.count ≤ 40
  constants : MerkleZeros.ZeroRoots m a.zeros

def Readable (a : Args) (p : Address) :=
  Within a.tree 1288 p ∨ Within a.zeros 1280 p ∨ Within a.depth 8 p

def Writable (a : Args) (p : Address) := Within a.out 32 p

abbrev rootAt := E1Hash2.rootAt

/-- In order from the lowest set bit to the highest, the roots still
pending in ETHLIB's snapshot climb. Unoccupied frontier slots are ignored. -/
def pending (m : Memory) (p size level : Nat) : Nat → List Root
  | 0 => []
  | n+1 =>
    let tail := pending m (p+32) size (level+1) n
    if size.testBit level then rootAt m p :: tail else tail

def calculate (m : Memory) (a : Args) : Except DepositTreeError Root := do
  let roots := pending m (a.tree+8) a.position 0 a.count
  let v ← DepositTreeSnapshot.climbFinalized roots a.position (zeroNode 0) 0 a.count
  mixInCount v a.position

def result (m : Memory) (a : Args) (s : Nat) (after : Memory) :=
  s = Status.OK ∧ calculate m a = .ok (rootAt after a.out)

def spec : Spec Args where
  name := "lantern_merkle_root"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ a p := ¬(Within a.depth 8 p ∨ Within a.tree 8 p)
  callees := ["lantern_sr_hash", "crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 784
    | .arm64 => 688
    | .riscv64 => 752

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

/-- At the deposit depth and in the deposit contract's count range this is
the published snapshot operation. The validator case uses the same ETHLIB
climb and count mix at its own depth. -/
theorem snapshot (m : Memory) (a : Args)
    (d : a.count = DEPOSIT_CONTRACT_TREE_DEPTH.toNat)
    (small : a.position < 2^a.count) :
    DepositTreeSnapshot.calculateRootOf
      (pending m (a.tree+8) a.position 0 a.count).reverse a.position = calculate m a := by
  unfold DepositTreeSnapshot.calculateRootOf calculate
  simp only [← d, Nat.not_le.mpr small, ↓reduceIte, List.reverse_reverse]
end Lantern.Reference.MerkleRoot
