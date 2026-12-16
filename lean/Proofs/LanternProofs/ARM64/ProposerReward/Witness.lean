import LanternProofs.ARM64.ProposerReward.Equal

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

open BaseReward (rootWords)

open GetBaseReward (early effective)
private def site : Site := ⟨⟨⟨0x501000,0x502000,0x504000,0x503000,.minimal⟩,0x505000⟩,0x500000⟩
private def base : BitVec 64 := 0x506000
private def sample : Args :=
  { preset := .minimal, fork := .phase0, state := 0x100000, stateBytes := 0x39c8,
    scratch := 0x200000, scratchBytes := 40, index := 0x220000, out := 0x300000 }

private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100000 || p == 0x101138 then 0xc8
  else if p == 0x101128 then 0x48
  else if p == 0x101130 || p == 0x103998 then 1
  else if p == 0x100001 || p == 0x101129 || p == 0x101139 then 0x39
  else if p == 0x200000 then 40
  else if p == 0x1800a0 || p == 0x180560 then 1
  else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x500000 then some (some Perm.rw,ram p)
      else if p.toNat < 0x501000 then (binary site.target (ValidatorReward.linkedArr true .minimal site.target site.callee site.root)).cells p
      else if p.toNat < 0x502000 then
        (binary site.callee (lantern_get_total_active_balance.linkedArr .minimal site.callee site.epoch)).cells p
      else if p.toNat < 0x503000 then (binary site.epoch (lantern_get_total_active_balance.c1LinkedArr site.epoch site.slot)).cells p
      else if p.toNat < 0x504000 then (binary site.slot (lantern_get_total_active_balance.c3Words .minimal)).cells p
      else if p.toNat < 0x506000 then (binary site.root rootWords).cells p
      else (binary base (linkedArr base site.target)).cells p }

private def sampleEnv : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.state)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.index)
  let s3 := s2.writeReg64 (argReg 2) (addr sample.scratch)
  let s4 := s3.writeReg64 (argReg 3) (addr sample.out)
  { state := { s4 with sp := 0x400000, pc := base, mem := wMem, status := .Running }
    base := base
    prog := Program.ofWords base (linkedWords base site.target)
    stackBytes := 160
    textBytes := 52
    entryOffset := 0
    mkEvent := mkEvent
    calleeName := fun x =>
      if x == site.target then "lantern_get_base_reward"
      else if x == site.callee then "lantern_get_total_active_balance"
      else if x == site.epoch then "lantern_get_current_epoch"
      else if x == site.slot then "lantern_compute_epoch_at_slot" else if x == site.root then "lantern_integer_squareroot" else "" }

private theorem wLoaded_helper (b : BitVec 64) (words : Array (BitVec 32)) (bytes_sz : Nat) (hlen : 4 * words.size = bytes_sz)
    (hb : b.toNat + bytes_sz ≤ 2 ^ 64) (halign : b.toNat % 4 = 0)
    (hagree : ∀ i : Nat, i < bytes_sz →
      wMem.cells (b + BitVec.ofNat 64 i) =
        (mkCodeMem b (Arm64.Program.ofWords b words.toList)).cells (b + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords b words.toList).CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded b words halign (by omega)
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hic : i < bytes_sz := by
    have hcl : (Arm64.Program.ofWords b words.toList).code.length = bytes_sz := by
      rw [ofWords_code_length]; simpa using hlen
    rwa [hcl] at hi
  have hpt := hbaseLoad.2.2 i hi
  have hcell := hagree i hic
  change wMem.read8 (b + BitVec.ofNat 64 i) = _ ∧
    wMem.perm (b + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (b + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩


private theorem wPerm (p : BitVec 64) (hp : p.toNat < 0x500000) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have cell : wMem.cells p = some (some Perm.rw,ram p) := ite_eq_left hp
  simp only [Arm64.Memory.canRead,Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,cell]
  exact ⟨rfl,rfl⟩

private theorem occupied (b : BitVec 64) (i n : Nat) (hi : i < n) (fits : b.toNat + n ≤ 2^64) :
    b.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b.toNat + n := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loaded0 :
    (Program.ofWords site.target (ValidatorReward.linkedArr true .minimal site.target site.callee site.root).toList).CodeLoaded wMem := by
  refine wLoaded_helper site.target _ 112 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.target i 112 hi (by decide)
  rw [show site.target.toNat = 5242880 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded1 :
    (Program.ofWords site.callee (lantern_get_total_active_balance.linkedArr .minimal site.callee site.epoch).toList).CodeLoaded wMem := by
  refine wLoaded_helper site.callee _ 180 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.callee i 180 hi (by decide)
  rw [show site.callee.toNat = 5246976 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded2 :
    (Program.ofWords site.epoch (lantern_get_total_active_balance.c1LinkedArr site.epoch site.slot).toList).CodeLoaded wMem := by
  refine wLoaded_helper site.epoch _ 24 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.epoch i 24 hi (by decide)
  rw [show site.epoch.toNat = 5251072 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded3 :
    (Program.ofWords site.slot (lantern_get_total_active_balance.c3Words .minimal).toList).CodeLoaded wMem := by
  refine wLoaded_helper site.slot _ 20 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.slot i 20 hi (by decide)
  rw [show site.slot.toNat = 5255168 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded4 :
    (Program.ofWords site.root rootWords.toList).CodeLoaded wMem := by
  refine wLoaded_helper site.root _ 80 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.root i 80 hi (by decide)
  rw [show site.root.toNat = 5259264 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loadedParent :
    (Program.ofWords base (linkedArr base site.target).toList).CodeLoaded wMem := by
  refine wLoaded_helper base _ 52 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied base i 52 hi (by decide)
  rw [show base.toNat = 0x506000 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rfl

private theorem sampleCount :
    GetTotalActiveBalance.validatorsCount wMem.read8 sample.toArgs = 1 := by
  decide

private theorem entry : Entry wMem.read8 sample := by
  refine ⟨rfl,?_⟩
  refine ⟨?_,by decide,by unfold Fits;decide,by unfold Apart;decide,by unfold Apart;decide,?_,?_⟩
  · have off : GetTotalActiveBalance.validatorsPartOffset wMem.read8 sample.toArgs = 0x3948 := by
      decide
    have sc : GetTotalActiveBalance.scratchSize wMem.read8 sample.toArgs = 40 := by
      decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [sampleCount,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,by decide,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide

  · rw [sampleCount];decide
  · intro _
    have val : effective wMem.read8 sample = 1 := by decide
    rw [val];decide

private theorem readRange (p : BitVec 64) (hp : readable wMem.read8 sample p) :
    p.toNat < 0x300000 := by
  unfold readable GetBaseReward.readable GetTotalActiveBalance.readable at hp
  have off : GetTotalActiveBalance.validatorsPartOffset wMem.read8 sample.toArgs = 0x3948 := by decide
  rw [sampleCount,off] at hp
  change (Within 0x100000 0x1be8 p ∨ Within 0x103948 128 p ∨ Within 0x200000 8 p) ∨
      Within 0x220000 8 p at hp
  unfold Within at hp
  omega

private theorem childLayout : ValidatorReward.Layout (child sampleEnv site sampleEnv.state) sample site.base := by
  have impossible (p : early sample = false) : False := by cases p
  refine ⟨rfl,rfl,by unfold CallReach callImm;decide,fun _ => by unfold CallReach callImm;decide,
    fun p => (impossible p).elim,fun p => (impossible p).elim,fun p => (impossible p).elim,
    fun p => (impossible p).elim,fun p => (impossible p).elim,rfl,loaded4,by unfold Fits; decide,?_,rfl,loaded1,
    by unfold Fits; decide,by unfold CallReach callImm; decide,by unfold CallReach callImm; decide,
    rfl,rfl,loaded2,loaded3,by unfold Fits; decide,by unfold Fits; decide,
    by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,?_,?_,?_,?_⟩
  · intro p hp
    change Within 0x504000 80 p at hp
    change ¬(0x400000 - 128 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x300000 8 p ∧ ¬Within 0x500000 112 p ∧
      ¬Within 0x501000 180 p ∧ ¬Within 0x502000 24 p ∧ ¬Within 0x503000 20 p
    unfold Within at hp ⊢; omega
  · intro p hp
    change Within 0x501000 180 p ∨ Within 0x502000 24 p ∨ Within 0x503000 20 p at hp
    change ¬(0x400000 - 128 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x300000 8 p ∧ ¬Within 0x500000 112 p
    unfold Within at hp ⊢; omega
  · intro p hp
    change (Within 0x100000 0x39c8 p ∨ Within 0x200000 40 p ∨ Within 0x300000 8 p) ∨ Within 0x220000 8 p at hp
    change ¬(0x400000 - 128 ≤ p.toNat ∧ p.toNat < 0x400000)
    unfold Within at hp; omega
  · intro p hp
    change Within 0x100000 0x39c8 p at hp
    exact (wPerm p (by unfold Within at hp; omega)).1
  · intro p hp
    change Within 0x200000 40 p at hp
    exact wPerm p (by unfold Within at hp; omega)

private theorem wLayout : Layout sampleEnv sample site := by
  refine ⟨rfl,rfl,by unfold CallReach callImm;decide,rfl,by unfold Fits;decide,loaded0,?_,childLayout,?_,?_,?_,?_⟩
  · intro p hp
    change Within 0x500000 112 p at hp
    change ¬(0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x506000 52 p ∧ ¬Within 0x300000 8 p
    unfold Within at hp ⊢;omega
  · intro p hp
    change Within 0x501000 180 p ∨ Within 0x502000 24 p ∨ Within 0x503000 20 p ∨ Within 0x504000 80 p at hp
    change ¬(0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x506000 52 p
    unfold Within at hp ⊢;omega
  · intro p hp
    change (Within 0x100000 0x39c8 p ∨ Within 0x200000 40 p ∨ Within 0x300000 8 p) ∨ Within 0x220000 8 p at hp
    change ¬(0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000)
    unfold Within at hp; omega
  · intro p hp
    change Within 0x100000 0x39c8 p at hp
    exact (wPerm p (by unfold Within at hp; omega)).1
  · intro p hp
    change Within 0x200000 40 p at hp
    exact wPerm p (by unfold Within at hp; omega)

theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,wMem.read8,sample,entry,?_,site,wLayout⟩
  refine ⟨⟨rfl,rfl,site.target,rfl⟩,rfl,?_⟩
  refine ⟨loadedParent,by change 0x506000 + 52 ≤ 2^64; decide,rfl,rfl,fun _ => rfl,
    by change 4 ≤ 8; decide,?_,?_,by change 0x400000 % 16 = 0; decide,rfl,by change 160 ≤ 0x400000; decide,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 4 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x220000,0x200000,0x300000] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    change 0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    change ¬Within 0x506000 52 p ∧ ¬readable wMem.read8 sample p ∧ ¬Within 0x300000 8 p
    exact ⟨by unfold Within; omega,fun x => by have := readRange p x; omega,by unfold Within; omega⟩
  · intro p hp
    change Within 0x300000 8 p at hp
    change ¬Within 0x506000 52 p
    unfold Within at hp ⊢; omega
  · intro p hp
    change 0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    exact wPerm p (by omega)
  · intro p hp
    exact (wPerm p (by have := readRange p hp; omega)).1
  · intro p hp
    change Within 0x300000 8 p at hp
    exact wPerm p (by unfold Within at hp; omega)

end Lantern.Proofs.ARM64.ProposerReward
