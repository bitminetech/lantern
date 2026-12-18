import LanternReference.ShuffledIndex

namespace Lantern.Reference.ComputeCommittee
open Lantern.Models Lantern.Contract
open ShuffledIndex (seedAt)
open EthLib.Consensus (computeCommittee ShuffleError)

structure Args where
  preset : Preset
  input : Nat
  seed : Nat
  index : Nat
  count : Nat
  work : Nat
  out : Nat
  inputBytes : Nat
  workBytes : Nat
  outBytes : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.input,a.seed,a.index,a.count,a.work,a.out]

def len (m : Memory) (a : Args) := u64At m (a.input + 16)
def start (m : Memory) (a : Args) := len m a * u64At m a.index / u64At m a.count
def stop (m : Memory) (a : Args) := len m a * (u64At m a.index + 1) / u64At m a.count
def width (m : Memory) (a : Args) := stop m a - start m a
def Enough (m : Memory) (a : Args) := 24 + 8 * width m a ≤ a.outBytes

structure Entry (m : Memory) (a : Args) : Prop where
  inputFit : Fits a.input a.inputBytes
  seedFit : Fits a.seed 32
  indexFit : Fits a.index 8
  countFit : Fits a.count 8
  workFit : Fits a.work a.workBytes
  outFit : Fits a.out a.outBytes
  inputAlign : a.input % 8 = 0
  seedAlign : a.seed % 8 = 0
  indexAlign : a.index % 8 = 0
  countAlign : a.count % 8 = 0
  workAlign : a.work % 8 = 0
  outAlign : a.out % 8 = 0
  outInput : Apart a.out a.outBytes a.input a.inputBytes
  outSeed : Apart a.out a.outBytes a.seed 32
  outIndex : Apart a.out a.outBytes a.index 8
  outCount : Apart a.out a.outBytes a.count 8
  workInput : Apart a.work a.workBytes a.input a.inputBytes
  workSeed : Apart a.work a.workBytes a.seed 32
  workIndex : Apart a.work a.workBytes a.index 8
  workCount : Apart a.work a.workBytes a.count 8
  workOut : Apart a.work a.workBytes a.out a.outBytes
  inputRoom : 24 + 8 * len m a ≤ a.inputBytes
  inputSize : u64At m a.input = a.inputBytes
  inputOffset : u64At m (a.input+8) = 24
  inputLimit : len m a ≤ 2^40
  workHeader : 8 ≤ a.workBytes
  outHeader : 8 ≤ a.outBytes
  workSize : u64At m a.work = a.workBytes
  outSize : u64At m a.out = a.outBytes

def Readable (a : Args) (q : Address) :=
  Within a.input a.inputBytes q ∨ Within a.seed 32 q ∨ Within a.index 8 q ∨
  Within a.count 8 q ∨ Within a.work a.workBytes q ∨ Within a.out 8 q

def Writable (a : Args) (q : Address) := Within a.out a.outBytes q

def value (m : Memory) (a : Args) (i : Nat) := u64At m (a.input+24+8*i)
def inputs (m : Memory) (a : Args) :=
  ((List.range (len m a)).map fun i => UInt64.ofNat (value m a i)).toArray

def reference (m : Memory) (a : Args) :=
  computeCommittee (GetRandaoMix.toEthLibPreset a.preset) (inputs m a) (seedAt m a.seed)
    (UInt64.ofNat (u64At m a.index)) (UInt64.ofNat (u64At m a.count))

def errorStatus : ShuffleError → Nat
  | .overflow .. => Status.INVALID_OVERFLOW
  | _ => Status.INVALID_SHUFFLED_INDEX

def HoldsList (b : Memory) (a : Args) (xs : Array UInt64) :=
  u64At b a.out = a.outBytes ∧ u64At b (a.out+8) = 24 ∧
  u64At b (a.out+16) = xs.size ∧ 24 + 8*xs.size ≤ a.outBytes ∧ xs.size ≤ 2^40 ∧
  ∀ i, (hi : i < xs.size) → u64At b (a.out+24+8*i) = xs[i].toNat

def result (m : Memory) (a : Args) (s : Nat) (b : Memory) :=
  (s = Status.OK ∧ ∃ xs, reference m a = .ok xs ∧ HoldsList b a xs) ∨
  ((∃ err, reference m a = .error err ∧ s = errorStatus err) ∨
    (s = Status.BUFFER_TOO_SMALL ∧ ¬Enough m a ∧ ∃ xs, reference m a = .ok xs)) ∧
      SameBytes m b a.out a.outBytes

def spec : Spec Args where
  name := "lantern_compute_committee"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient := Enough
  secret _ a q := (Within a.work a.workBytes q ∧ a.work+8 ≤ q.toNat) ∨
    (Within a.out a.outBytes q ∧ a.out+8 ≤ q.toNat)
  callees := ["lantern_compute_shuffled_index","lantern_sha256_short","crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 960
    | .arm64 => 864
    | .riscv64 => 928

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ enough h
  rcases h with h | ⟨⟨err,_,hs⟩|h,_⟩
  · rw [h.1];decide
  · rw [hs];cases err <;> simp [errorStatus,Status.INVALID_OVERFLOW,Status.INVALID_SHUFFLED_INDEX,Status.BUFFER_TOO_SMALL]
  · exact (h.2.1 enough).elim

end Lantern.Reference.ComputeCommittee
