import LanternReference.ShuffledIndex

namespace Lantern.Reference.ShuffledPermutation
open Lantern.Models Lantern.Contract
open ShuffledIndex (seedAt)
open EthLib.Consensus (computeShuffledPermutation)

structure Args where
  preset : Preset
  count : Nat
  seed : Nat
  work : Nat
  out : Nat
  workBytes : Nat
  outBytes : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.count,a.seed,a.work,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  countFit : Fits a.count 8
  seedFit : Fits a.seed 32
  workFit : Fits a.work a.workBytes
  outFit : Fits a.out a.outBytes
  countAlign : a.count % 8 = 0
  seedAlign : a.seed % 8 = 0
  workAlign : a.work % 8 = 0
  outAlign : a.out % 8 = 0
  outCount : Apart a.out a.outBytes a.count 8
  outSeed : Apart a.out a.outBytes a.seed 32
  workCount : Apart a.work a.workBytes a.count 8
  workSeed : Apart a.work a.workBytes a.seed 32
  workOut : Apart a.work a.workBytes a.out a.outBytes
  workHeader : 8 ≤ a.workBytes
  outHeader : 8 ≤ a.outBytes
  workSize : u64At m a.work = a.workBytes
  outSize : u64At m a.out = a.outBytes

def Readable (a : Args) (q : Address) :=
  Within a.count 8 q ∨ Within a.seed 32 q ∨ Within a.work 8 q ∨ Within a.out 8 q

def Writable (a : Args) (q : Address) :=
  Within a.work a.workBytes q ∨ Within a.out a.outBytes q

def buckets (n : Nat) := (n+255)/256
def Enough (a : Args) (n : Nat) :=
  8 + 32*buckets n ≤ a.workBytes ∧ 24 + 8*n ≤ a.outBytes

def reference (m : Memory) (a : Args) :=
  computeShuffledPermutation (GetRandaoMix.toEthLibPreset a.preset)
    (UInt64.ofNat (u64At m a.count)) (seedAt m a.seed)

def HoldsList (b : Memory) (a : Args) (xs : Array UInt64) :=
  u64At b a.out = a.outBytes ∧ u64At b (a.out+8) = 24 ∧
  u64At b (a.out+16) = xs.size ∧ 24 + 8*xs.size ≤ a.outBytes ∧
  ∀ i, (hi : i < xs.size) → u64At b (a.out+24+8*i) = xs[i].toNat

def result (m : Memory) (a : Args) (s : Nat) (b : Memory) :=
  u64At b a.work = a.workBytes ∧
  ((s = Status.OK ∧ Enough a (u64At m a.count) ∧ ∃ xs, reference m a = .ok xs ∧ HoldsList b a xs) ∨
    ((s = Status.INVALID_SHUFFLED_INDEX ∧ (∃ err, reference m a = .error err)) ∨
     (s = Status.BUFFER_TOO_SMALL ∧ u64At m a.count ≤ 2^40 ∧ ¬Enough a (u64At m a.count))) ∧
      SameBytes m b a.out a.outBytes ∧ SameBytes m b a.work a.workBytes)

def spec : Spec Args where
  name := "lantern_compute_shuffled_permutation"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient m a := Enough a (u64At m a.count)
  secret _ a q := (Within a.work a.workBytes q ∧ a.work+8 ≤ q.toNat) ∨
    (Within a.out a.outBytes q ∧ a.out+8 ≤ q.toNat)
  callees := ["lantern_sha256_short","crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 832
    | .arm64 => 736
    | .riscv64 => 800

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ enough h
  rcases h.2 with h | ⟨h|h,_⟩
  · rw [h.1];decide
  · rw [h.1];decide
  · exact (h.2.2 enough).elim

end Lantern.Reference.ShuffledPermutation
