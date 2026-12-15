import LanternProofs.ARM64.ActivationChurn.Equal

namespace Lantern.Proofs.ARM64.ActivationChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


private def site : Site := ⟨⟨0x501000,0x502000,0x503000,.minimal⟩,0x500000⟩
private def base : BitVec 64 := 0x4ff000
private def sample : Args :=
  { preset := .minimal, fork := .gloas, state := 0x100000, stateBytes := 0x3948,
    scratch := 0x200000, scratchBytes := 32, config := 0x180000, out := 0x300000 }

private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100000 || p == 0x101128 || p == 0x101138 then 0x48
  else if p == 0x100001 || p == 0x101129 || p == 0x101139 then 0x39
  else if p == 0x200000 then 32
  else if p == 0x1800a0 || p == 0x180558 then 1
  else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem (k : Kind) : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x4ff000 then some (some Perm.rw,ram p)
      else if p.toNat < 0x500000 then (binary base (linkedArr k base site.target)).cells p
      else if p.toNat < 0x501000 then (binary site.target (Lantern.Proofs.ARM64.BalanceChurn.linkedArr k site.target site.callee)).cells p
      else if p.toNat < 0x502000 then
        (binary site.callee (lantern_get_total_active_balance.linkedArr .minimal site.callee site.epoch)).cells p
      else if p.toNat < 0x503000 then (binary site.epoch (lantern_get_total_active_balance.c1LinkedArr site.epoch site.slot)).cells p
      else (binary site.slot (lantern_get_total_active_balance.c3Words .minimal)).cells p }

private def sampleEnv (k : Kind) : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.state)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.config)
  let s3 := s2.writeReg64 (argReg 2) (addr sample.scratch)
  let s4 := s3.writeReg64 (argReg 3) (addr sample.out)
  { state := { s4 with sp := 0x400000, pc := base, mem := wMem k, status := .Running }
    base := base
    prog := Program.ofWords base (linkedWords k base site.target)
    stackBytes := 160
    textBytes := 4 * count k
    entryOffset := 0
    mkEvent := mkEvent
    calleeName := fun x =>
      if x == site.target then (Lantern.Reference.BalanceChurn.spec k).name
      else if x == site.callee then "lantern_get_total_active_balance"
      else if x == site.epoch then "lantern_get_current_epoch"
      else if x == site.slot then "lantern_compute_epoch_at_slot" else "" }

private theorem wLoaded_helper (k : Kind) (b : BitVec 64) (words : Array (BitVec 32)) (bytes_sz : Nat) (hlen : 4 * words.size = bytes_sz)
    (hb : b.toNat + bytes_sz ≤ 2 ^ 64) (halign : b.toNat % 4 = 0)
    (hagree : ∀ i : Nat, i < bytes_sz →
      (wMem k).cells (b + BitVec.ofNat 64 i) =
        (mkCodeMem b (Arm64.Program.ofWords b words.toList)).cells (b + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords b words.toList).CodeLoaded (wMem k) := by
  have hbaseLoad := mkCodeMem_codeLoaded b words halign (by omega)
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hic : i < bytes_sz := by
    have hcl : (Arm64.Program.ofWords b words.toList).code.length = bytes_sz := by
      rw [ofWords_code_length]; simpa using hlen
    rwa [hcl] at hi
  have hpt := hbaseLoad.2.2 i hi
  have hcell := hagree i hic
  change (wMem k).read8 (b + BitVec.ofNat 64 i) = _ ∧
    (wMem k).perm (b + BitVec.ofNat 64 i) = some Perm.rx ∧
    (wMem k).isLazyFree (b + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩


private theorem wPerm (k : Kind) (p : BitVec 64) (hp : p.toNat < 0x4ff000) :
    (wMem k).canRead p 1 = true ∧ (wMem k).canWrite p 1 = true := by
  have cell : (wMem k).cells p = some (some Perm.rw,ram p) := ite_eq_left hp
  simp only [Arm64.Memory.canRead,Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,cell]
  exact ⟨rfl,rfl⟩

private theorem occupied (b : BitVec 64) (i n : Nat) (hi : i < n) (fits : b.toNat + n ≤ 2^64) :
    b.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b.toNat + n := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loaded0 (k : Kind) :
    (Program.ofWords base (linkedArr k base site.target).toList).CodeLoaded (wMem k) := by
  refine wLoaded_helper k base _ (4 * count k) (by cases k <;> rfl) (by cases k <;> decide) (by decide) ?_
  intro i hi
  have bounds := occupied base i (4 * count k) hi (by cases k <;> decide)
  rw [show base.toNat = 5238784 from rfl] at bounds
  have : count k ≤ 17 := by cases k <;> decide
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem innerLoaded (k : Kind) :
    (Program.ofWords site.target (Lantern.Proofs.ARM64.BalanceChurn.linkedArr k site.target site.callee).toList).CodeLoaded (wMem k) := by
  refine wLoaded_helper k site.target _ 88 (by cases k <;> rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.target i 88 hi (by decide)
  rw [show site.target.toNat = 5242880 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded1 (k : Kind) :
    (Program.ofWords site.callee (lantern_get_total_active_balance.linkedArr .minimal site.callee site.epoch).toList).CodeLoaded (wMem k) := by
  refine wLoaded_helper k site.callee _ 180 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.callee i 180 hi (by decide)
  rw [show site.callee.toNat = 5246976 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded2 (k : Kind) :
    (Program.ofWords site.epoch (lantern_get_total_active_balance.c1LinkedArr site.epoch site.slot).toList).CodeLoaded (wMem k) := by
  refine wLoaded_helper k site.epoch _ 24 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.epoch i 24 hi (by decide)
  rw [show site.epoch.toNat = 5251072 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded3 (k : Kind) :
    (Program.ofWords site.slot (lantern_get_total_active_balance.c3Words .minimal).toList).CodeLoaded (wMem k) := by
  refine wLoaded_helper k site.slot _ 20 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.slot i 20 hi (by decide)
  rw [show site.slot.toNat = 5255168 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rfl

private theorem vcZero (k : Kind) :
    GetTotalActiveBalance.validatorsCount (wMem k).read8 sample.toBalance = 0 := by
  cases k <;> decide

private theorem entry (k : Kind) : Entry k (wMem k).read8 sample := by
  refine ⟨?_,?_,by unfold Fits; decide,by decide,by unfold Apart; decide,
    by unfold Apart; decide,?_⟩
  · cases k <;> simp [Lantern.Reference.BalanceChurn.supported,sample]
  · have off : GetTotalActiveBalance.validatorsPartOffset (wMem k).read8 sample.toBalance = 0x3948 := by
      cases k <;> decide
    have sc : GetTotalActiveBalance.scratchSize (wMem k).read8 sample.toBalance = 32 := by
      cases k <;> decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [vcZero,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals cases k <;> first | decide | unfold Fits; decide
  · cases k <;> decide

private theorem readRange (k : Kind) (p : BitVec 64) (hp : readable k (wMem k).read8 sample p) :
    p.toNat < 0x300000 := by
  rcases hp with hp|hc
  rotate_left
  · change Within (0x180000 + capOffset k) 8 p at hc
    have : capOffset k ≤ 1384 := by cases k <;> decide
    unfold Within at hc; omega
  unfold Lantern.Reference.BalanceChurn.readable GetTotalActiveBalance.readable at hp
  rw [vcZero] at hp
  have bound : Lantern.Reference.BalanceChurn.divisorOffset k ≤ 1368 := by cases k <;> decide
  change (Within 0x100000 0x1be8 p ∨ Within _ (128 * 0) p ∨ Within 0x200000 8 p) ∨
    Within (0x180000 + Lantern.Reference.BalanceChurn.divisorOffset k) 8 p ∨ Within (0x180000 + 176) 8 p at hp
  unfold Within at hp
  omega

private theorem nested (k : Kind) : Lantern.Proofs.ARM64.BalanceChurn.Layout k (child k (sampleEnv k) site (sampleEnv k).state) sample site.toSite := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,by cases k <;> unfold CallReach callImm <;> decide,rfl,loaded1 k,
    by unfold Fits; decide,by unfold CallReach callImm; decide,by unfold CallReach callImm; decide,
    rfl,rfl,loaded2 k,loaded3 k,by unfold Fits; decide,by unfold Fits; decide,
    by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,?_,?_,?_,?_⟩
  · intro p hp
    change Within 0x501000 180 p ∨ Within 0x502000 24 p ∨ Within 0x503000 20 p at hp
    change ¬(0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x300000 8 p ∧ ¬Within 0x500000 88 p
    unfold Within at hp ⊢; omega
  · intro p hp
    change (Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
      Within 0x180000 1928 p at hp
    change ¬(0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000)
    unfold Within at hp; omega
  · intro p hp
    change Within 0x100000 0x3948 p at hp
    exact (wPerm k p (by unfold Within at hp; omega)).1
  · intro p hp
    change Within 0x200000 32 p at hp
    exact wPerm k p (by unfold Within at hp; omega)

private theorem wLayout (k : Kind) : Layout k (sampleEnv k) sample site := by
  have size : count k ≤ 17 := by cases k <;> decide
  refine ⟨rfl,rfl,rfl,rfl,by cases k <;> unfold CallReach callImm <;> decide,rfl,innerLoaded k,
    by unfold Fits; decide,?_,nested k,?_,?_,?_,?_⟩
  · intro p hp
    change Within 0x500000 88 p at hp
    change ¬(0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x300000 8 p ∧ ¬Within 0x4ff000 (4 * count k) p
    unfold Within at hp ⊢; omega
  · intro p hp
    change Within 0x501000 180 p ∨ Within 0x502000 24 p ∨ Within 0x503000 20 p at hp
    change ¬(0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x300000 8 p ∧ ¬Within 0x4ff000 (4 * count k) p
    unfold Within at hp ⊢; omega
  · intro p hp
    change (Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
      Within 0x180000 1928 p at hp
    change ¬(0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000)
    unfold Within at hp; omega
  · intro p hp
    change Within 0x100000 0x3948 p at hp
    exact (wPerm k p (by unfold Within at hp; omega)).1
  · intro p hp
    change Within 0x200000 32 p at hp
    exact wPerm k p (by unfold Within at hp; omega)

theorem nonVacuity (k : Kind) : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  have size : count k ≤ 17 := by cases k <;> decide
  refine ⟨sampleEnv k,(wMem k).read8,sample,entry k,?_,site,wLayout k⟩
  refine ⟨loaded0 k,by change 0x4ff000 + 4 * count k ≤ 2^64; omega,rfl,rfl,fun _ => rfl,
    by change 4 ≤ 8; decide,?_,?_,by change 0x400000 % 16 = 0; decide,rfl,by change 160 ≤ 0x400000; decide,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 4 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x180000,0x200000,0x300000] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    change 0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    change ¬Within 0x4ff000 (4 * count k) p ∧ ¬readable k (wMem k).read8 sample p ∧ ¬Within 0x300000 8 p
    exact ⟨by unfold Within; omega,fun x => by have := readRange k p x; omega,by unfold Within; omega⟩
  · intro p hp
    change Within 0x300000 8 p at hp
    change ¬Within 0x4ff000 (4 * count k) p
    unfold Within at hp ⊢; omega
  · intro p hp
    change 0x400000 - 160 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    exact wPerm k p (by omega)
  · intro p hp
    exact (wPerm k p (by have := readRange k p hp; omega)).1
  · intro p hp
    change Within 0x300000 8 p at hp
    exact wPerm k p (by unfold Within at hp; omega)

end Lantern.Proofs.ARM64.ActivationChurn
