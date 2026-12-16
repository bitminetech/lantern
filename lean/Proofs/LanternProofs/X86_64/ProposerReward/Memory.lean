import LanternProofs.X86_64.ProposerReward.Control

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)

open BaseReward (addCode addLoaded addLower)
open GetBaseReward (effective)
def site : Site := ⟨ValidatorReward.site,0x500000⟩
def base : BitVec 64 := 0x4ff000
def parentBytes := linkedBytes (site.target - (base+18#64))
def childBytes := ValidatorReward.parentBytes
def sample : Args :=
  { preset := .minimal, fork := .phase0, state := 0x100000, stateBytes := 0x39c8,
    scratch := 0x200000, scratchBytes := 40, index := 0x220000, out := 0x300000 }

def activeBytes := lantern_get_total_active_balance.linkedBytes (site.epoch - (site.callee + 33#64)) .minimal
def epochBytes := lantern_get_total_active_balance.c1LinkedBytes (site.slot - (site.epoch + 9#64))
def slotBytes := lantern_get_total_active_balance.c3Bytes .minimal

def word0 := ByteArray.mk #[200, 57, 0, 0, 0, 0, 0, 0]
def word1 := ByteArray.mk #[72, 57, 0, 0, 0, 0, 0, 0]
def word2 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0]
def word3 := ByteArray.mk #[200, 57, 0, 0, 0, 0, 0, 0]
def word4 := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0]
def word6 := ByteArray.mk #[40, 0, 0, 0, 0, 0, 0, 0]
def word7 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]

def wMem : Mem :=
  addCode 0x100000 word0 <|
  addCode 0x101128 word1 <|
  addCode 0x101130 word2 <|
  addCode 0x101138 word3 <|
  addCode 0x103998 word4 <|
  addCode 0x200000 word6 <|
  addCode 0x220000 word7 <|
  addCode 0x400008 word7 <|
  addCode base parentBytes <|
  addCode site.target childBytes <|
  addCode site.callee activeBytes <|
  addCode site.epoch epochBytes <|
  addCode site.slot slotBytes <|
  addCode site.root rootBytes <|
  { bytes := [] }

theorem loaded8 : bytesLoaded parentBytes base wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by rw [parentBytes,linkedBytes_size]; decide)

theorem loadedChild : bytesLoaded childBytes site.target wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  exact addLoaded _ _ _ (by unfold childBytes ValidatorReward.parentBytes;rw [ValidatorReward.linkedBytes_size];decide)

theorem loaded9 : bytesLoaded activeBytes site.callee wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by unfold childBytes ValidatorReward.parentBytes;rw [ValidatorReward.linkedBytes_size];decide) ?_
  exact addLoaded _ _ _ (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide)

theorem loaded10 : bytesLoaded epochBytes site.epoch wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by unfold childBytes ValidatorReward.parentBytes;rw [ValidatorReward.linkedBytes_size];decide) ?_
  refine addLower (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide) ?_
  exact addLoaded _ _ _ (by decide)

theorem loaded11 : bytesLoaded slotBytes site.slot wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by unfold childBytes ValidatorReward.parentBytes;rw [ValidatorReward.linkedBytes_size];decide) ?_
  refine addLower (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by decide)

theorem loaded12 : bytesLoaded rootBytes site.root wMem := by
  unfold wMem
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by rw [parentBytes,linkedBytes_size]; decide) ?_
  refine addLower (by unfold childBytes ValidatorReward.parentBytes;rw [ValidatorReward.linkedBytes_size];decide) ?_
  refine addLower (by rw [activeBytes,lantern_get_total_active_balance.linkedBytes_size]; decide) ?_
  refine addLower (by decide) ?_
  refine addLower (by decide) ?_
  exact addLoaded _ _ _ (by decide)

private theorem sampleCount :
    GetTotalActiveBalance.validatorsCount wMem.read sample.toArgs = 1 := by
  decide +kernel

theorem wEntry : Entry wMem.read sample := by
  refine ⟨rfl,?_⟩
  refine ⟨?_,by decide,by unfold Fits;decide,by unfold Apart;decide,by unfold Apart;decide,?_,?_⟩
  · have off : GetTotalActiveBalance.validatorsPartOffset wMem.read sample.toArgs = 0x3948 := by
      decide +kernel
    have sc : GetTotalActiveBalance.scratchSize wMem.read sample.toArgs = 40 := by
      decide +kernel
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [sampleCount,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,by decide,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide

  · rw [sampleCount];decide +kernel
  · intro _
    have val : effective wMem.read sample = 1 := by decide +kernel
    rw [val];decide

theorem readRange (p : BitVec 64) (hp : readable wMem.read sample p) :
    p.toNat < 0x300000 := by
  unfold readable GetBaseReward.readable GetTotalActiveBalance.readable at hp
  have off : GetTotalActiveBalance.validatorsPartOffset wMem.read sample.toArgs = 0x3948 := by decide +kernel
  rw [sampleCount,off] at hp
  change (Within 0x100000 0x1be8 p ∨ Within 0x103948 128 p ∨ Within 0x200000 8 p) ∨
      Within 0x220000 8 p at hp
  unfold Within at hp
  omega

end Lantern.Proofs.X86_64.ProposerReward
