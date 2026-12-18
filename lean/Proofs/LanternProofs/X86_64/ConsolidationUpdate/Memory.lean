import LanternProofs.X86_64.BalanceChurn.Memory
import LanternProofs.X86_64.GloasConsolidation.Memory
import LanternProofs.X86_64.ConsolidationUpdate.Safe

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


def site : Site := ⟨0x500000,Lantern.Proofs.X86_64.BalanceChurn.site⟩
def base : BitVec 64 := 0x4fff20
def sample : Args :=
  { preset := .minimal, fork := .gloas, state := 0x100000, stateBytes := 0x3948,
    scratch := 0x200000, scratchBytes := 32, config := 0x180000, out := 0x300000, amount := 0x310000, verdict := 0x320000 }


def parentBytes := imageBytes .minimal true
def wMem : Mem := Lantern.Proofs.X86_64.GloasConsolidation.addCode base parentBytes (Lantern.Proofs.X86_64.GloasConsolidation.wMem .minimal)
theorem rootFit : base.toNat + parentBytes.size ≤ 0x500000 := by
  unfold parentBytes;rw [bodySize];decide

theorem loaded : bytesLoaded parentBytes base wMem :=
  Lantern.Proofs.X86_64.GloasConsolidation.addLoaded _ _ _ (Nat.le_trans rootFit (by decide))

theorem loaded8 : bytesLoaded (Lantern.Proofs.X86_64.GloasConsolidation.parentBytes .minimal) Lantern.Proofs.X86_64.GloasConsolidation.base wMem :=
  Lantern.Proofs.X86_64.GloasConsolidation.addLower (Nat.le_trans rootFit (by decide)) (Lantern.Proofs.X86_64.GloasConsolidation.loaded8 .minimal)

theorem loaded9 : bytesLoaded Lantern.Proofs.X86_64.GloasConsolidation.activeBytes Lantern.Proofs.X86_64.GloasConsolidation.site.callee wMem :=
  Lantern.Proofs.X86_64.GloasConsolidation.addLower (Nat.le_trans rootFit (by decide)) (Lantern.Proofs.X86_64.GloasConsolidation.loaded9 .minimal)

theorem loaded10 : bytesLoaded Lantern.Proofs.X86_64.GloasConsolidation.epochBytes Lantern.Proofs.X86_64.GloasConsolidation.site.epoch wMem :=
  Lantern.Proofs.X86_64.GloasConsolidation.addLower (Nat.le_trans rootFit (by decide)) (Lantern.Proofs.X86_64.GloasConsolidation.loaded10 .minimal)

theorem loaded11 : bytesLoaded Lantern.Proofs.X86_64.GloasConsolidation.slotBytes Lantern.Proofs.X86_64.GloasConsolidation.site.slot wMem :=
  Lantern.Proofs.X86_64.GloasConsolidation.addLower (Nat.le_trans rootFit (by decide)) (Lantern.Proofs.X86_64.GloasConsolidation.loaded11 .minimal)
private theorem count :
    GetTotalActiveBalance.validatorsCount (wMem).read sample.toBalance = 0 := by
  decide +kernel

theorem wEntry : Lantern.Reference.GetConsolidationChurnLimit.GloasEntry (wMem).read sample.toLimit := by
  refine ⟨?_,?_,by unfold Fits; decide,by decide,by unfold Apart; decide,
    by unfold Apart; decide,?_⟩
  · rfl
  · have off : GetTotalActiveBalance.validatorsPartOffset (wMem).read sample.toBalance = 0x3948 := by
      decide +kernel
    have sc : GetTotalActiveBalance.scratchSize (wMem).read sample.toBalance = 32 := by
      decide +kernel
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide
  · decide +kernel


theorem sampleEntry : Entry .consolidation wMem.read sample := by
  refine ⟨wEntry,Or.inr (Or.inr rfl),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits; decide | unfold Apart; decide

theorem smallArg (p : Val) (hp : argumentByte sample p) : p.toNat < 0x330000 := by
  change ((Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
    Within 0x180000 1928 p) ∨ Within 0x310000 8 p ∨ Within 0x320000 8 p at hp
  unfold Within at hp;omega

end Lantern.Proofs.X86_64.ConsolidationUpdate
