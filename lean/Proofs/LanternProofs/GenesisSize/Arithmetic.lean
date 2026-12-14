import LanternReference.GenesisSize

/-! Exact natural-number guards for the Phase 0 ISA replays. -/

namespace Lantern.Proofs.GenesisSize

open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Models

structure Counts where
  deposits : Nat
  validatorRoom : Nat
  voteRoom : Nat
  rootRoom : Nat
  attestationRoom : Nat
  deriving DecidableEq

def Counts.fromMemory (m : Memory) (a : Args) : Counts :=
  ⟨u64At m a.depositCount, u64At m a.room, u64At m (a.room + 8),
    u64At m (a.room + 48), u64At m (a.room + 56)⟩

def validatorCount (x : Counts) : Nat := x.deposits + x.validatorRoom
def validatorBytes (x : Counts) : Nat := validatorCount x * 136
def voteBytes (x : Counts) : Nat := x.voteRoom * 72
def rootBytes (x : Counts) : Nat := x.rootRoom * 32
def attestationBytes (x : Counts) : Nat := x.attestationRoom * 848

def afterValidators (p : Preset) (x : Counts) : Nat := fixedBytes p + validatorBytes x
def afterVotes (p : Preset) (x : Counts) : Nat := afterValidators p x + voteBytes x
def afterRoots (p : Preset) (x : Counts) : Nat := afterVotes p x + rootBytes x
def afterAttestations (p : Preset) (x : Counts) : Nat := afterRoots p x + attestationBytes x

theorem afterAttestations_exact (p : Preset) (x : Counts) :
    afterAttestations p x =
      exactSize p x.deposits x.validatorRoom x.voteRoom x.rootRoom x.attestationRoom := by
  rw [exactSize, pendingAttestationStride_eq]
  rfl

inductive Guard where
  | count
  | validatorProduct | validatorTotal
  | voteProduct | voteTotal
  | rootProduct | rootTotal
  | attestationProduct | attestationTotal
  deriving DecidableEq, Repr

def guards : List Guard :=
  [.count, .validatorProduct, .validatorTotal, .voteProduct, .voteTotal,
   .rootProduct, .rootTotal, .attestationProduct, .attestationTotal]

def guarded (p : Preset) (x : Counts) : Guard → Nat
  | .count => validatorCount x
  | .validatorProduct => validatorBytes x
  | .validatorTotal => afterValidators p x
  | .voteProduct => voteBytes x
  | .voteTotal => afterVotes p x
  | .rootProduct => rootBytes x
  | .rootTotal => afterRoots p x
  | .attestationProduct => attestationBytes x
  | .attestationTotal => afterAttestations p x

def firstOverflow (p : Preset) (x : Counts) : Option Guard :=
  guards.find? fun g => decide (2 ^ 64 ≤ guarded p x g)

theorem guardBound (p : Preset) (x : Counts) (g : Guard) :
    guarded p x g ≤ afterAttestations p x := by
  cases g <;> simp only [guarded, afterAttestations, afterRoots, afterVotes, afterValidators,
    validatorBytes, voteBytes, rootBytes, attestationBytes] <;> omega

theorem firstOverflow_eq_none (p : Preset) (x : Counts) :
    firstOverflow p x = none ↔ afterAttestations p x < 2 ^ 64 := by
  unfold firstOverflow
  rw [List.find?_eq_none]
  constructor
  · intro hall
    have h : ¬2 ^ 64 ≤ afterAttestations p x := by
      intro hge
      exact hall .attestationTotal (by decide) (by simp [guarded, hge])
    omega
  · intro h g _
    have := guardBound p x g
    simp only [Bool.not_eq_true, decide_eq_false_iff_not]
    omega

theorem firstOverflow_memorySize (m : Memory) (a : Args) :
    firstOverflow a.preset (Counts.fromMemory m a) = none ↔ memorySize m a < 2 ^ 64 := by
  rw [firstOverflow_eq_none, afterAttestations_exact]
  rfl

end Lantern.Proofs.GenesisSize
