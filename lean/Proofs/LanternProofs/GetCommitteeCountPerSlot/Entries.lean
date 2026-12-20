import LanternProofs.GetCommitteeCountPerSlot.Query

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract Lantern.Models
attribute [local irreducible] count seed required keyMatches
set_option maxHeartbeats 1600000
variable {a : Args} {m b : Memory} {q : Nat}

/-- Temporary seed and roots, 128-byte probe, result and table pointer. -/
structure Local (a : Args) (q : Nat) : Prop where
  aligned : q % 8 = 0
  fits : Fits q 240
  state : Apart q 240 a.state a.extent
  epoch : Apart q 240 a.epoch 8
  cache : Apart q 240 a.cache a.cacheBytes

def seedArgs (a : Args) (q : Nat) : GetSeed.Args :=
  ⟨a.preset,a.state,a.epoch,q+32,q,a.extent⟩

def keyArgs (m : Memory) (a : Args) (q : Nat) : CommitteeKey.Args :=
  {lookupKey m a with out := q}

theorem stateRoom (he : Entry m a) :
    GetActiveValidatorIndices.beaconStateMinBytes a.preset ≤ a.extent := by
  have := he.extent
  have := he.minimum
  omega

theorem seedEntry (he : Entry m a) (l : Local a q) :
    GetSeed.entry b (seedArgs a q) := by
  have fit := l.fits
  have al := l.aligned
  have s := l.state
  have e := l.epoch
  have w := stateRoom he
  rw [show GetActiveValidatorIndices.beaconStateMinBytes a.preset =
      GetRandaoMix.beaconStateMinBytes a.preset by cases a.preset <;> rfl] at w
  refine ⟨he.stateAligned, he.stateFit, he.epochAligned, he.epochFit, ?_, ?_, l.aligned,
    ?_, ?_, ?_, ?_, w⟩ <;> simp only [Fits,Apart,seedArgs] at * <;> omega

theorem keyRoom (he : Entry m a) : 184+32*CommitteeKey.window a.preset ≤ a.extent := by
  apply Nat.le_trans _ (stateRoom he)
  cases a.preset <;> decide

theorem keyEntry (he : Entry m a) (l : Local a q)
    (hs : SameBytes m b a.state a.extent) (ep : SameBytes m b a.epoch 8) :
    CommitteeKey.Entry b (keyArgs m a q) := by
  have f := he.stateFit
  have fit := l.fits
  have s := l.state
  have e := l.epoch
  have room := keyRoom he
  refine ⟨?_,he.stateAligned,he.epochFit,he.epochAligned,?_,l.aligned,?_,?_,
    sameRead ep,sameWord hs (x := a.state+48) (by omega) (by omega)⟩ <;>
    simp only [keyArgs,lookupKey,CommitteeKey.extent,Fits,Apart] at * <;> omega

theorem probeEntry (c : Cache m a) (l : Local a q) (h : Query m b a (q+96)) :
    CommitteeFind.Entry b (probe a (q+96)) := by
  have al := l.aligned
  have off := c.aligned
  have ram := l.fits
  have fit := c.extent
  have s := l.cache
  have room := c.room
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.valid,h.ways,h.step,?_,?_⟩ <;>
    simp only [probe,Fits,Apart,stride] at * <;> omega

open GetRandaoMix (randaoMixesOffset epochsPerHistoricalVector toEthLibPreset)

theorem mixAgreement (he : Entry m a) (hs : SameBytes m b a.state a.extent) :
    GetRandaoMix.stateAt a.preset b a.state = GetRandaoMix.stateAt a.preset m a.state := by
  have room : randaoMixesOffset a.preset + 32 * epochsPerHistoricalVector a.preset ≤
      a.extent := by
    apply Nat.le_trans _ (stateRoom he)
    cases a.preset <;> decide
  have eq : (fun idx : Fin (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR.toNat =>
      Vector.ofFn fun j : Fin 32 =>
        byteAt b (a.state+randaoMixesOffset a.preset+32*idx.val+j.val)) =
      (fun idx : Fin (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR.toNat =>
      Vector.ofFn fun j : Fin 32 =>
        byteAt m (a.state+randaoMixesOffset a.preset+32*idx.val+j.val)) := by
    funext i
    apply congrArg Vector.ofFn
    funext j
    have lim : i.val < epochsPerHistoricalVector a.preset :=
      Nat.lt_of_lt_of_eq i.isLt (GetRandaoMix.epochsPerHistoricalVector_eq _)
    simp only [Nat.add_assoc]
    exact congrArg UInt8.ofBitVec (hs _ (by omega))
  unfold GetRandaoMix.stateAt
  rw [eq]

theorem seedAgreement (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8) (domain : u32At b (q+32) = 1) :
    GetSeed.ethLibSeed b (seedArgs a q) = seed m a := by
  have d : GetSeed.domainTypeAt b (q+32) = EthLib.Consensus.DOMAIN_BEACON_ATTESTER := by
    apply Vector.ext
    intro j hj
    simp only [GetSeed.domainTypeAt,Vector.getElem_ofFn]
    rw [← GetSeed.byteAt_eq_readLE_shift _ _ 4 j hj,show readLE b (q+32) 4 = 1 from domain]
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl <;> rfl
  unfold seed GetSeed.ethLibSeed
  simp only [seedArgs, mixAgreement he hs, d, show u64At b a.epoch = u64At m a.epoch from sameRead ep]

end Lantern.Reference.GetCommitteeCountPerSlot
