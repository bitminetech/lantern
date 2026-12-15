import LanternProofs.X86_64.ActivationChurn.Frame

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def site : Site := ⟨Lantern.Proofs.X86_64.BalanceChurn.base,Lantern.Proofs.X86_64.BalanceChurn.site⟩
def base : BitVec 64 := 0x4ff000
abbrev sample := Lantern.Proofs.X86_64.BalanceChurn.sample

def parentBytes (k : Kind) := linkedBytes (site.callee - (base + 23#64)) k

def wMem (k : Kind) : Mem := Lantern.Proofs.X86_64.BalanceChurn.addCode base (parentBytes k) (Lantern.Proofs.X86_64.BalanceChurn.wMem k)

theorem rootFit (k : Kind) : base.toNat + (parentBytes k).size ≤ 0x500000 := by
  unfold parentBytes
  rw [linkedBytes_size]
  decide

theorem loaded (k : Kind) : bytesLoaded (parentBytes k) base (wMem k) :=
  Lantern.Proofs.X86_64.BalanceChurn.addLoaded _ _ _ (Nat.le_trans (rootFit k) (by decide))

theorem loaded8 (k : Kind) : bytesLoaded (Lantern.Proofs.X86_64.BalanceChurn.parentBytes k) Lantern.Proofs.X86_64.BalanceChurn.base (wMem k) :=
  Lantern.Proofs.X86_64.BalanceChurn.addLower (Nat.le_trans (rootFit k) (by decide)) (Lantern.Proofs.X86_64.BalanceChurn.loaded8 k)

theorem loaded9 (k : Kind) : bytesLoaded Lantern.Proofs.X86_64.BalanceChurn.activeBytes Lantern.Proofs.X86_64.BalanceChurn.site.callee (wMem k) :=
  Lantern.Proofs.X86_64.BalanceChurn.addLower (Nat.le_trans (rootFit k) (by decide)) (Lantern.Proofs.X86_64.BalanceChurn.loaded9 k)

theorem loaded10 (k : Kind) : bytesLoaded Lantern.Proofs.X86_64.BalanceChurn.epochBytes Lantern.Proofs.X86_64.BalanceChurn.site.epoch (wMem k) :=
  Lantern.Proofs.X86_64.BalanceChurn.addLower (Nat.le_trans (rootFit k) (by decide)) (Lantern.Proofs.X86_64.BalanceChurn.loaded10 k)

theorem loaded11 (k : Kind) : bytesLoaded Lantern.Proofs.X86_64.BalanceChurn.slotBytes Lantern.Proofs.X86_64.BalanceChurn.site.slot (wMem k) :=
  Lantern.Proofs.X86_64.BalanceChurn.addLower (Nat.le_trans (rootFit k) (by decide)) (Lantern.Proofs.X86_64.BalanceChurn.loaded11 k)
private theorem count (k : Kind) :
    GetTotalActiveBalance.validatorsCount (wMem k).read sample.toBalance = 0 := by
  cases k <;> decide +kernel

theorem wEntry (k : Kind) : Entry k (wMem k).read sample := by
  refine ⟨?_,?_,by unfold Fits; decide,by decide,by unfold Apart; decide,
    by unfold Apart; decide,?_⟩
  · cases k <;> simp [Lantern.Reference.BalanceChurn.supported,sample,Lantern.Proofs.X86_64.BalanceChurn.sample]
  · have off : GetTotalActiveBalance.validatorsPartOffset (wMem k).read sample.toBalance = 0x3948 := by
      cases k <;> decide +kernel
    have sc : GetTotalActiveBalance.scratchSize (wMem k).read sample.toBalance = 32 := by
      cases k <;> decide +kernel
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals cases k <;> first | decide | unfold Fits; decide
  · cases k <;> decide +kernel

theorem readRange (k : Kind) (p : BitVec 64) (hp : readable k (wMem k).read sample p) :
    p.toNat < 0x300000 := by
  rcases hp with hp|cap
  rotate_left
  · have off : capOffset k ≤ 1384 := by cases k <;> decide
    change Within (0x180000 + capOffset k) 8 p at cap
    unfold Within at cap
    omega
  unfold Lantern.Reference.BalanceChurn.readable GetTotalActiveBalance.readable at hp
  rw [count] at hp
  have bound : Lantern.Reference.BalanceChurn.divisorOffset k ≤ 1368 := by cases k <;> decide +kernel
  change (Within 0x100000 0x1be8 p ∨ Within _ (128 * 0) p ∨ Within 0x200000 8 p) ∨
    Within (0x180000 + Lantern.Reference.BalanceChurn.divisorOffset k) 8 p ∨ Within (0x180000 + 176) 8 p at hp
  unfold Within at hp
  omega

end Lantern.Proofs.X86_64.ActivationChurn
