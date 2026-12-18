import EthLib.Consensus.Shuffle
import LanternReference.GetRandaoMix
import LanternReference.Sha256Short

namespace Lantern.Reference.ShuffledIndex
open Lantern.Models Lantern.Contract
open EthLib.Consensus (computeShuffledIndex)

structure Args where
  preset : Preset
  index : Nat
  count : Nat
  seed : Nat
  work : Nat
  out : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.index,a.count,a.seed,a.work,a.out]

/-- The extent is independent of the header. The shuffle uses only its
stack frame for temporary bytes and accepts a header-only scratch area. -/
structure Entry (m : Memory) (a : Args) : Prop where
  indexFit : Fits a.index 8
  countFit : Fits a.count 8
  seedFit : Fits a.seed 32
  workFit : Fits a.work a.capacity
  outFit : Fits a.out 8
  indexAlign : a.index % 8 = 0
  countAlign : a.count % 8 = 0
  seedAlign : a.seed % 8 = 0
  workAlign : a.work % 8 = 0
  outAlign : a.out % 8 = 0
  outIndex : Apart a.out 8 a.index 8
  outCount : Apart a.out 8 a.count 8
  outSeed : Apart a.out 8 a.seed 32
  workIndex : Apart a.work a.capacity a.index 8
  workCount : Apart a.work a.capacity a.count 8
  workSeed : Apart a.work a.capacity a.seed 32
  workOut : Apart a.work a.capacity a.out 8
  header : 8 ≤ a.capacity
  size : u64At m a.work = a.capacity

def Readable (a : Args) (q : Address) :=
  Within a.index 8 q ∨ Within a.count 8 q ∨ Within a.seed 32 q ∨ Within a.work a.capacity q

def Writable (a : Args) (q : Address) := Within a.out 8 q

abbrev Seed := Vector UInt8 32
def seedAt (m : Memory) (p : Nat) : Seed := Vector.ofFn fun j => byteAt m (p+j.val)

def reference (m : Memory) (a : Args) :=
  computeShuffledIndex (GetRandaoMix.toEthLibPreset a.preset)
    (UInt64.ofNat (u64At m a.index)) (UInt64.ofNat (u64At m a.count)) (seedAt m a.seed)

def result (m : Memory) (a : Args) (s : Nat) (after : Memory) : Prop :=
  (s = Status.OK ∧ ∃ i, reference m a = .ok i ∧ HoldsU64 after a.out i.toNat) ∨
  (s = Status.INVALID_SHUFFLED_INDEX ∧ (∃ err, reference m a = .error err) ∧ SameBytes m after a.out 8)

def spec : Spec Args where
  name := "lantern_compute_shuffled_index"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ a q := Within a.work a.capacity q ∧ a.work+8 ≤ q.toNat
  callees := ["lantern_sha256_short","crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 832
    | .arm64 => 736
    | .riscv64 => 800

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ _ h
  rcases h with h | h <;> rw [h.1] <;> decide

end Lantern.Reference.ShuffledIndex
