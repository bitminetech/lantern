import LanternProofs.ARM64.ConsolidationUpdate.Layer

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

private def site : Site := ⟨⟨0x501000,0x502000,0x503000,.minimal⟩,0x500000⟩
private def base : BitVec 64 := 0x500000
private def start : BitVec 64 := 0x4fff30
private def sample : Args :=
  { preset := .minimal, fork := .gloas, state := 0x100000, stateBytes := 0x3948,
    scratch := 0x200000, scratchBytes := 32, config := 0x180000, out := 0x300000, amount := 0x310000, verdict := 0x320000 }

private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100000 || p == 0x101128 || p == 0x101138 then 0x48
  else if p == 0x100001 || p == 0x101129 || p == 0x101139 then 0x39
  else if p == 0x200000 then 32
  else if p == 0x1800a0 || p == 0x180560 then 1
  else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x4fff30 then some (some Perm.rw,ram p)
      else if p.toNat < 0x500000 then (binary start (linkedArr .minimal true start base)).cells p
      else if p.toNat < 0x501000 then (binary base (Lantern.Proofs.ARM64.GloasConsolidation.linkedArr .minimal base site.callee)).cells p
      else if p.toNat < 0x502000 then
        (binary site.callee (lantern_get_total_active_balance.linkedArr .minimal site.callee site.epoch)).cells p
      else if p.toNat < 0x503000 then (binary site.epoch (lantern_get_total_active_balance.c1LinkedArr site.epoch site.slot)).cells p
      else (binary site.slot (lantern_get_total_active_balance.c3Words .minimal)).cells p }

private def sampleEnv : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.state)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.amount)
  let s3 := s2.writeReg64 (argReg 2) (addr sample.config)
  let s4 := s3.writeReg64 (argReg 3) (addr sample.scratch)
  let s5 := s4.writeReg64 (argReg 4) (addr sample.out)
  let s6 := s5.writeReg64 (argReg 5) (addr sample.verdict)
  { state := { s6 with sp := 0x400000, pc := start, mem := wMem, status := .Running }
    base := start
    prog := Program.ofWords start (linkedWords .minimal true start base)
    stackBytes := 224
    textBytes := 196
    entryOffset := 0
    mkEvent := mkEvent
    calleeName := fun x =>
      if x == base then "lantern_get_consolidation_churn_limit"
      else if x == site.callee then "lantern_get_total_active_balance"
      else if x == site.epoch then "lantern_get_current_epoch"
      else if x == site.slot then "lantern_compute_epoch_at_slot" else "" }

private theorem wLoaded_helper (b : BitVec 64) (words : Array (BitVec 32)) (bytes_sz : Nat) (hlen : 4 * words.size = bytes_sz)
    (hb : b.toNat + bytes_sz ≤ 2 ^ 64) (halign : b.toNat % 4 = 0)
    (hagree : ∀ i : Nat, i < bytes_sz →
      (wMem).cells (b + BitVec.ofNat 64 i) =
        (mkCodeMem b (Arm64.Program.ofWords b words.toList)).cells (b + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords b words.toList).CodeLoaded (wMem) := by
  have hbaseLoad := mkCodeMem_codeLoaded b words halign (by omega)
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hic : i < bytes_sz := by
    have hcl : (Arm64.Program.ofWords b words.toList).code.length = bytes_sz := by
      rw [ofWords_code_length]; simpa using hlen
    rwa [hcl] at hi
  have hpt := hbaseLoad.2.2 i hi
  have hcell := hagree i hic
  change (wMem).read8 (b + BitVec.ofNat 64 i) = _ ∧
    (wMem).perm (b + BitVec.ofNat 64 i) = some Perm.rx ∧
    (wMem).isLazyFree (b + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩


private theorem wPerm (p : BitVec 64) (hp : p.toNat < 0x4fff30) :
    (wMem).canRead p 1 = true ∧ (wMem).canWrite p 1 = true := by
  have cell : (wMem).cells p = some (some Perm.rw,ram p) := ite_eq_left hp
  simp only [Arm64.Memory.canRead,Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,cell]
  exact ⟨rfl,rfl⟩

private theorem occupied (b : BitVec 64) (i n : Nat) (hi : i < n) (fits : b.toNat + n ≤ 2^64) :
    b.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b.toNat + n := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loadedParent :
    (Program.ofWords start (linkedArr .minimal true start base).toList).CodeLoaded wMem := by
  refine wLoaded_helper start _ 196 rfl (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied start i 196 hi (by decide)
  rw [show start.toNat = 0x4fff30 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  rfl

private theorem loaded0 :
    (Program.ofWords base (Lantern.Proofs.ARM64.GloasConsolidation.linkedArr .minimal base site.callee).toList).CodeLoaded (wMem) := by
  refine wLoaded_helper base _ 76 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied base i 76 hi (by decide)
  rw [show base.toNat = 5242880 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loaded1 :
    (Program.ofWords site.callee (lantern_get_total_active_balance.linkedArr .minimal site.callee site.epoch).toList).CodeLoaded (wMem) := by
  refine wLoaded_helper site.callee _ 180 (by rfl) (by decide) (by decide) ?_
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

private theorem loaded2 :
    (Program.ofWords site.epoch (lantern_get_total_active_balance.c1LinkedArr site.epoch site.slot).toList).CodeLoaded (wMem) := by
  refine wLoaded_helper site.epoch _ 24 (by rfl) (by decide) (by decide) ?_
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

private theorem loaded3 :
    (Program.ofWords site.slot (lantern_get_total_active_balance.c3Words .minimal).toList).CodeLoaded (wMem) := by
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
  rw [ite_eq_right (by omega)]
  rfl

private theorem count :
    GetTotalActiveBalance.validatorsCount (wMem).read8 sample.toBalance = 0 := by
  decide

private theorem childEntry : Lantern.Reference.GetConsolidationChurnLimit.GloasEntry wMem.read8 sample.toLimit := by
  refine ⟨?_,?_,by unfold Fits; decide,by decide,by unfold Apart; decide,
    by unfold Apart; decide,?_⟩
  · rfl
  · have off : GetTotalActiveBalance.validatorsPartOffset (wMem).read8 sample.toBalance = 0x3948 := by
      decide
    have sc : GetTotalActiveBalance.scratchSize (wMem).read8 sample.toBalance = 32 := by
      decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide
  · decide

private theorem inner : Lantern.Proofs.ARM64.GloasConsolidation.Layout .minimal (sub sampleEnv sample site sampleEnv.state) sample.toLimit (lateSite site) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,by unfold CallReach callImm;decide,rfl,loaded1,
    by unfold Fits; decide,by unfold CallReach callImm; decide,by unfold CallReach callImm; decide,
    rfl,rfl,loaded2,loaded3,by unfold Fits; decide,by unfold Fits; decide,
    by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,?_,?_,?_,?_⟩
  · intro p hp
    change Within 0x501000 180 p ∨ Within 0x502000 24 p ∨ Within 0x503000 20 p at hp
    change ¬(0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x300000 8 p ∧ ¬Within 0x500000 76 p
    unfold Within at hp ⊢; omega
  · intro p hp
    change (Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
      Within 0x180000 1928 p at hp
    change ¬(0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000)
    unfold Within at hp; omega
  · intro p hp
    change Within 0x100000 0x3948 p at hp
    exact (wPerm p (by unfold Within at hp; omega)).1
  · intro p hp
    change Within 0x200000 32 p at hp
    exact wPerm p (by unfold Within at hp; omega)


private theorem entry : Entry .consolidation wMem.read8 sample := by
  refine ⟨childEntry,.inr (.inr rfl),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits;decide | unfold Apart;decide

private theorem argsBound (p : Reference.Address) (hp : argumentByte sample p) :
    p.toNat < 0x330000 := by
  change ((Within 0x100000 0x3948 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p) ∨
    Within 0x180000 1928 p) ∨ Within 0x310000 8 p ∨ Within 0x320000 8 p at hp
  unfold Within at hp;omega

private theorem disjoint (p : Reference.Address) (hp : 0x500000 ≤ p.toNat) :
    ¬stack sampleEnv p ∧ ¬writable .consolidation sample p ∧ ¬image sampleEnv p := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · change _ ∧ p.toNat < 0x400000 at h;omega
  · have := argsBound p (writtenArg entry h);omega
  · change Within 0x4fff30 196 p at h;unfold Within at h;omega

private theorem wLayout : Layout sampleEnv sample site := by
  refine ⟨loaded0,by change Fits 0x500000 76;unfold Fits;decide,?_,inner,
    fun h => False.elim (Bool.noConfusion (show true = false from h)),?_,?_,?_⟩
  · intro p hp
    exact disjoint p hp.1
  · intro p hp
    change Within 0x501000 180 p ∨ Within 0x502000 24 p ∨ Within 0x503000 20 p at hp
    exact disjoint p (by unfold Within at hp;omega)
  · intro p hp hs
    change 0x400000 - 224 ≤ p.toNat ∧ p.toNat < 0x400000 at hs
    have := argsBound p hp;omega
  · intro p hp
    change Within 0x200000 32 p at hp
    exact wPerm p (by unfold Within at hp;omega)

theorem nonVacuity : ∃ e m a, Entry .consolidation m a ∧ admitted e m a ∧ ∃ l, Layout e a l := by
  refine ⟨sampleEnv,wMem.read8,sample,entry,?_,site,wLayout⟩
  refine ⟨⟨rfl,rfl,rfl,rfl,by unfold CallReach callImm;decide,rfl,loadedParent⟩,?_⟩
  refine ⟨loadedParent,by change 0x4fff30+196 ≤ 2^64;decide,rfl,rfl,fun _ => rfl,
    by change 6 ≤ 8;decide,?_,?_,by change 0x400000 % 16 = 0;decide,rfl,by change 224 ≤ 0x400000;decide,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 6 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x310000,0x180000,0x200000,0x300000,0x320000] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    refine ⟨?_,fun h => wLayout.separate p (argument entry h) hp,
      fun h => wLayout.separate p (writtenArg entry h) hp⟩
    change 0x400000 - 224 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    change ¬Within 0x4fff30 196 p
    unfold Within;omega
  · intro p hp
    have := argsBound p (writtenArg entry hp)
    change ¬Within 0x4fff30 196 p
    unfold Within;omega
  · intro p hp
    change 0x400000 - 224 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    exact wPerm p (by omega)
  · exact fun p hp => (wPerm p (by have := argsBound p (argument entry hp);omega)).1
  · exact fun p hp => wPerm p (by have := argsBound p (writtenArg entry hp);omega)

end Lantern.Proofs.ARM64.ConsolidationUpdate
