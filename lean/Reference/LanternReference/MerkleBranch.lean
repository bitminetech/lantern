import EthLib.Serialization.Ssz.Merkle.Branch
import LanternReference.SrHash

namespace Lantern.Reference.MerkleBranch
open Lantern.Contract

/-- Six caller pointers. The readable extent and the public index are tied
to the two scalar inputs. The extent is provided by the caller independently. -/
structure Args where
  leaf : Nat
  branch : Nat
  depth : Nat
  index : Nat
  root : Nat
  out : Nat
  count : Nat
  position : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.leaf,a.branch,a.depth,a.index,a.root,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  leafFit : Fits a.leaf 32
  branchAddr : a.branch < 2^64
  branchFit : Fits a.branch (32*a.count)
  depthFit : Fits a.depth 8
  indexFit : Fits a.index 8
  rootFit : Fits a.root 32
  outFit : Fits a.out 8
  leafAlign : a.leaf % 8 = 0
  branchAlign : a.branch % 8 = 0
  depthAlign : a.depth % 8 = 0
  indexAlign : a.index % 8 = 0
  rootAlign : a.root % 8 = 0
  outAlign : a.out % 8 = 0
  outLeaf : Apart a.out 8 a.leaf 32
  outBranch : Apart a.out 8 a.branch (32*a.count)
  outDepth : Apart a.out 8 a.depth 8
  outIndex : Apart a.out 8 a.index 8
  outRoot : Apart a.out 8 a.root 32
  depthValue : u64At m a.depth = a.count
  indexValue : u64At m a.index = a.position

def Readable (a : Args) (p : Address) :=
  Within a.leaf 32 p ∨ Within a.branch (32*a.count) p ∨ Within a.depth 8 p ∨
  Within a.index 8 p ∨ Within a.root 32 p

def Writable (a : Args) (p : Address) := Within a.out 8 p

abbrev Root := Vector UInt8 32
abbrev rootAt := E1Hash2.rootAt

def siblings (m : Memory) (p : Nat) : Nat → List Root
  | 0 => []
  | n+1 => rootAt m p :: siblings m (p+32) n

def valid (m : Memory) (a : Args) : Bool :=
  EthLib.Serialization.Ssz.isValidMerkleBranch (rootAt m a.leaf)
    (siblings m a.branch a.count) a.count a.position (rootAt m a.root)

def result (m : Memory) (a : Args) (s : Nat) (after : Memory) :=
  s = Status.OK ∧ HoldsU64 after a.out (valid m a).toNat

def spec : Spec Args where
  name := "lantern_is_valid_merkle_branch"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ a p := ¬(Within a.depth 8 p ∨ Within a.index 8 p)
  callees := ["lantern_sr_hash", "crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 752
    | .arm64 => 656
    | .riscv64 => 720

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rw [h.1]
  decide

end Lantern.Reference.MerkleBranch
