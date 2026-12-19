import LanternReference.GetIndexedPayloadAttestation
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.GetPtc

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


theorem sizes (a : Args) :
    0 < groups a.preset ∧ groups a.preset ≤ 8 ∧ 0 < bits a.preset ∧ bits a.preset ≤ 64 ∧
    count a.preset = groups a.preset * bits a.preset ∧ count a.preset ≤ 512 ∧
    56 ≤ extent a.preset := by
  cases a.preset <;> decide

theorem availableEq (he : Entry m a) : GetPtc.available m (query a) ↔ available a := by
  unfold GetPtc.available GetPtc.epoch GetPtc.nowEpoch
  rw [show GetPtc.current m (query a) = a.current from he.current,
    show GetPtc.requested m (query a) = a.requested from he.requested,
    show GetPtc.forkEpoch m (query a) = a.forkEpoch from he.forkEpoch]
  rfl

theorem indexEq (he : Entry m a) : GetPtc.index m (query a) = index a := by
  unfold GetPtc.index GetPtc.nowEpoch
  rw [show GetPtc.current m (query a) = a.current from he.current,
    show GetPtc.requested m (query a) = a.requested from he.requested]
  rfl

theorem signersEq (he : Entry m a) (hit : available a) :
    ptcAttesters (GetPtc.committee m (query a) (index a)) (attestation m a).aggregationBits =
      signers a := by
  let seats := GetPtc.committee m (query a) (index a)
  let flags := (attestation m a).aggregationBits.bits
  have pair : seats.toList.zip flags.toList =
      (List.range (count a.preset)).map (fun i => (a.members i, chosen a i)) := by
    apply List.ext_getElem
    · simp [seats,flags,count,query]
    intro i _ hi
    rw [List.length_map,List.length_range] at hi
    rw [List.getElem_zip,List.getElem_map,List.getElem_range]
    simp only [seats,flags,GetPtc.committee,attestation,Vector.getElem_toList,Vector.getElem_ofFn]
    exact Prod.ext (by change UInt64.ofNat (u64At m (seat a i)) = a.members i
                       rw [he.members hit i hi,UInt64.ofNat_toNat]) rfl
  unfold ptcAttesters
  dsimp only [seats,flags] at pair
  erw [pair,List.filterMap_map]
  rfl

theorem agreement (he : Entry m a) : Agreement m a := by
  intro cfg st hs
  have p := GetPtc.eval hs
  rw [indexEq he,show GetPtc.requested m (query a) = a.requested from he.requested] at p
  unfold getIndexedPayloadAttestation
  rw [show (attestation m a).data.slot = UInt64.ofNat a.requested from rfl]
  cases e : getPtc cfg st (by decide) (UInt64.ofNat a.requested) with
  | error err =>
    rw [e] at p
    have no : ¬available a := by
      intro h
      rw [ite_eq_left ((availableEq he).mpr h)] at p
      contradiction
    exact no
  | ok v =>
    rw [e] at p
    have ok : GetPtc.available m (query a) := by
      apply Decidable.byContradiction
      intro bad
      rw [ite_eq_right bad] at p
      contradiction
    rw [ite_eq_left ok] at p
    have eq := Option.some.inj p
    subst v
    have hit := (availableEq he).mp ok
    refine ⟨hit,?_,rfl,rfl⟩
    simp only [signersEq he hit]
    rfl

theorem selectedLe (a : Args) (i : Nat) : (selected a i).length ≤ i := by
  unfold selected
  exact Nat.le_trans (List.length_filterMap_le ..) (by simp)

theorem oneMore (a : Args) (i : Nat) :
    selected a (i+1) = selected a i ++ (if chosen a i then [a.members i] else []) := by
  unfold selected
  rw [List.range_succ,List.filterMap_append]
  cases h : chosen a i <;> simp [h]

theorem prefixLe (a : Args) (h : i ≤ j) :
    (selected a i).length ≤ (selected a j).length := by
  induction j with
  | zero => have eq : i = 0 := by omega
            rw [eq];exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq];exact Nat.le_refl _
    have prev := ih (by omega)
    rw [oneMore,List.length_append];omega

end Lantern.Proofs.GetIndexedPayloadAttestation
