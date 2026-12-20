import LanternProofs.BlockRoom.Path
import LanternProofs.BlockRoom.Access

namespace Lantern.Reference.BlockRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

open GenesisSize (ethPreset)
open SaturatingSub (u64At_lt)

theorem Entry.extentLt (he : Entry m a) : a.extent < cap := he.stateSize ▸ u64At_lt m _
theorem Entry.tableWord (he : Entry m a) (i : Nat) (al : i%8=0) (hi : i ≤ 128) :
    Grant a false (a.table+i) := by
  have := he.tableFit
  have ha := he.tableAligned
  unfold Fits at this
  refine ⟨by unfold Fits;omega,by omega,fun x hx => Or.inr (Or.inr ?_)⟩
  unfold Within at *;omega

theorem Entry.bodyWord (he : Entry m a) (lo : a.body ≤ p)
    (hi : p+8 ≤ a.body+a.length) (al : p%8=0) : Grant a false p := by
  have := he.bodyFit
  unfold Fits at this
  refine ⟨by unfold Fits;omega,al,fun x hx => Or.inr (Or.inl ?_)⟩
  unfold Within at *;omega

theorem Entry.sizeWord (he : Entry m a) : Grant a false a.state :=
  he.stateWord (Nat.le_refl _) (Nat.add_le_add_left he.stateHeader _) he.stateAligned

theorem Header.word (v : Header m a i) (he : Entry m a) : Grant a false (a.slot i) := by
  have := he.stateAligned
  have h := v.aligned
  have h' := v.fit
  unfold Args.slot
  apply he.stateWord <;> omega

theorem Part.word (v : Part m a i n) (he : Entry m a) : Grant a false (a.slot i+8) := by
  have := he.stateAligned
  have h := v.start.aligned
  have h' := v.fits
  unfold Args.slot
  apply he.stateWord <;> omega

theorem Pending.word (v : Pending m a i n ns) (he : Entry m a) : Grant a false (a.slot i+8) := by
  have := he.stateAligned
  have h := v.start.aligned
  have h' := v.fits
  unfold Args.slot
  apply he.stateWord <;> omega

theorem Pending.walk (v : Pending m a i n ns) (he : Entry m a) : Walk m a (a.state+a.first i) ns := by
  have := he.stateAligned
  have h := v.aligned
  have h' := v.live
  have b := v.bound
  exact ⟨by omega,by omega,by omega,v.shape⟩

theorem Part.ordered (v : Part m a i n) : a.first i ≤ a.first (i+8) :=
  Nat.le_trans (Nat.le_add_right _ _) v.live

theorem Part.spaceLt (v : Part m a i n) (he : Entry m a) : a.space i < cap :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt v.stop.inside he.extentLt)

theorem Part.wordsLt (v : Part m a i n) (he : Entry m a) : a.space i / 8 < cap :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (v.spaceLt he)

theorem wordCapacity (a : Args) (i n grow : Nat) :
    (a.count i + grow)*n ≤ a.space i / 8 ↔ a.room i (n*8) grow := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 8),Nat.mul_assoc]
  rfl

theorem attStride (a : Args) : a.attBytes = a.growth.attestations * 424 := by
  unfold Args.attBytes
  suffices ∀ p, GenesisSize.pendingAttestationStride p = 424 by rw [this]
  intro p; cases p <;> decide

theorem withdrawLt (a : Args) : a.withdrawBytes < cap := by
  unfold Args.withdrawBytes
  cases a.preset <;> decide

theorem phaseLegacy (a : Args) (h : a.fork = .phase0) : a.legacy := by
  simp [Args.legacy,h]

theorem parentExecution (a : Args) (h : a.fork = .gloas) : a.execution := by
  simp [Args.execution,SlotsRoom.deposits,h]

theorem phaseNoRequests (a : Args) (h : a.fork = .phase0) : ¬a.execution := by
  simp [Args.execution,SlotsRoom.deposits,h]

theorem noParent (a : Args) (h : ¬a.execution) : a.fork ≠ .gloas :=
  fun eq => h (parentExecution a eq)

theorem Registry.extraLt (v : Registry m a) : a.extra ≤ 16 := by
  have l := v.limit
  have eq : (ethPreset a.preset).MAX_DEPOSITS.toNat = 16 := by cases a.preset <;> decide
  rw [eq] at l
  unfold Args.extra
  split <;> omega

theorem Registry.attLt (v : Registry m a) (hp : a.fork = .phase0) : a.attBytes < cap := by
  have l := v.attLimit hp
  have eq : (ethPreset a.preset).MAX_ATTESTATIONS.toNat = 128 := by cases a.preset <;> decide
  rw [eq] at l
  rw [attStride]
  unfold cap;omega

theorem Registry.needLt (v : Registry m a) (hi : i ∈ [8,16,24,32,40])
    (ok : i ≤ 16 ∨ a.fork ≠ .phase0) (hn : n ≤ 128) : (a.count i+a.extra)*n < cap := by
  have lim := v.size i hi ok
  have eq : (ethPreset a.preset).VALIDATOR_REGISTRY_LIMIT.toNat = 2^40 := by cases a.preset <;> decide
  rw [eq] at lim
  have l := v.extraLt
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hn)
  unfold cap;omega

theorem need0 (he : Entry m a) (v : Part m a 0 72) :
    (a.count 0+1)*9 < cap := by
  have := v.live
  have hi := v.stop.inside
  have le := he.extentLt
  unfold cap at *;omega

theorem need64 (he : Entry m a) (v : Part m a 64 192) (bound : a.pending < 2^58) :
    (a.count 64+a.pending)*24 < cap := by
  have := v.live
  have hi := v.stop.inside
  have le := he.extentLt
  unfold cap at *;omega

theorem need72 (he : Entry m a) (v : Part m a 72 24) (bound : a.growth.withdrawals < 2^58) :
    (a.count 72+a.growth.withdrawals)*3 < cap := by
  have := v.live
  have hi := v.stop.inside
  have le := he.extentLt
  unfold cap at *;omega

theorem need80 (he : Entry m a) (v : Part m a 80 16) (bound : a.growth.consolidations < 2^58) :
    (a.count 80+a.growth.consolidations)*2 < cap := by
  have := v.live
  have hi := v.stop.inside
  have le := he.extentLt
  unfold cap at *;omega

theorem need88 (he : Entry m a) (v : Part m a 88 96) (bound : a.growth.builders < 2^58) :
    (a.count 88+a.growth.builders)*12 < cap := by
  have := v.live
  have hi := v.stop.inside
  have le := he.extentLt
  unfold cap at *;omega

theorem need96 (he : Entry m a) (v : Part m a 96 40) :
    (a.count 96+1)*5 < cap := by
  have := v.live
  have hi := v.stop.inside
  have le := he.extentLt
  unfold cap at *;omega

theorem zero16 (a : Args) : a.field 16 = 0 ↔ ¬a.legacy := by
  try revert h
  cases a with | mk p f => cases p <;> cases f <;> simp [Args.field,Args.legacy,Args.execution,SlotsRoom.deposits,SlotsRoom.registry,StateCopySize.fixed] <;> decide

theorem zero40 (a : Args) (h : a.legacy) : a.field 40 = 0 ↔ a.fork = .phase0 := by
  try revert h
  cases a with | mk p f => cases p <;> cases f <;> simp [Args.field,Args.legacy,Args.execution,SlotsRoom.deposits,SlotsRoom.registry,StateCopySize.fixed] <;> decide

theorem zero56 (a : Args) : a.field 56 = 0 ↔ ¬a.execution := by
  try revert h
  cases a with | mk p f => cases p <;> cases f <;> simp [Args.field,Args.legacy,Args.execution,SlotsRoom.deposits,SlotsRoom.registry,StateCopySize.fixed] <;> decide

theorem zero88 (a : Args) : a.field 88 = 0 ↔ a.fork ≠ .gloas := by
  try revert h
  cases a with | mk p f => cases p <;> cases f <;> simp [Args.field,Args.legacy,Args.execution,SlotsRoom.deposits,SlotsRoom.registry,StateCopySize.fixed] <;> decide

end Lantern.Reference.BlockRoom
