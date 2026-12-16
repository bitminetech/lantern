import LanternProofs.ARM64.DbFindRoot.Control

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


private def site : Site := ⟨0x500000⟩
private def base : BitVec 64 := 0x506000
private def sample : Args := ⟨.mainnet, 0x100000, 0x200000, 0x300000, 1, 72, 64, 0, 64⟩

private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100018 || p == 0x100028 then 64 else if p == 0x100030 then 1 else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x500000 then some (some Perm.rw,ram p)
      else if p.toNat < 0x501000 then (binary site.target (Lantern.ARM64.DbFind.words)).cells p
      else (binary base (linkedArr base site.target)).cells p }

private def sampleEnv : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.table)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.query)

  let s3 := s2.writeReg64 (argReg 2) (addr sample.out)
  { state := { s3 with sp := 0x400000, pc := base, mem := wMem, status := .Running }
    base := base
    prog := Program.ofWords base (linkedWords base site.target)
    stackBytes := 16
    textBytes := 56
    entryOffset := 0
    mkEvent := mkEvent
    calleeName := fun _ => "lantern_db_find" }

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
    (Program.ofWords site.target (Lantern.ARM64.DbFind.words).toList).CodeLoaded wMem := by
  refine wLoaded_helper site.target _ 152 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.target i 152 hi (by decide)
  rw [show site.target.toNat = 5242880 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loadedParent :
    (Program.ofWords base (linkedArr base site.target).toList).CodeLoaded wMem := by
  refine wLoaded_helper base _ 56 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied base i 56 hi (by decide)
  rw [show base.toNat = 0x506000 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rfl

private theorem entry : Entry wMem.read8 sample := by
  have empty (i) (hi : i < sample.count) : Lantern.Reference.DbFind.stored wMem.read8 sample i = 0 := by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    decide +kernel
  refine ⟨?_,fun i hi ne => (ne (empty i hi)).elim⟩
  constructor
  all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | exact ⟨0,rfl⟩ |
    exact (fun i hi => by rw [empty i hi];exact Nat.zero_le _) | (decide +kernel)

private theorem readRange (p : BitVec 64) (hp : Readable sample p) :
    0x100000 ≤ p.toNat ∧ p.toNat < 0x300008 := by
  change (Within 0x100000 72 p ∨ Within 0x200000 32 p) ∨ Within 0x300000 8 p at hp
  unfold Within at hp;omega

private theorem wLayout : Layout sampleEnv sample site := by
  refine ⟨rfl,by unfold CallReach callImm;decide,rfl,by unfold Fits;decide,loaded0,?_⟩
  intro p hp
  change Within 0x500000 152 p at hp
  change ¬(0x400000 - 16 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x506000 56 p ∧ ¬Within 0x300000 8 p
  unfold Within at hp ⊢;omega

theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,wMem.read8,sample,entry,?_,site,wLayout⟩
  refine ⟨⟨rfl,rfl,site.target,rfl⟩,rfl,?_⟩
  refine ⟨loadedParent,by change 0x506000 + 56 ≤ 2^64; decide,rfl,rfl,fun _ => rfl,
    by change 3 ≤ 8; decide,?_,?_,by change 0x400000 % 16 = 0; decide,rfl,by change 16 ≤ 0x400000; decide,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 3 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x200000,0x300000] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    change 0x400000 - 16 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    change ¬Within 0x506000 56 p ∧ ¬Readable sample p ∧ ¬Within 0x300000 8 p
    exact ⟨by unfold Within; omega,fun x => by have := readRange p x; omega,by unfold Within; omega⟩
  · intro p hp
    change Within 0x300000 8 p at hp
    change ¬Within 0x506000 56 p
    unfold Within at hp ⊢; omega
  · intro p hp
    change 0x400000 - 16 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    exact wPerm p (by omega)
  · intro p hp
    exact (wPerm p (by have := readRange p hp; omega)).1
  · intro p hp
    change Within 0x300000 8 p at hp
    exact wPerm p (by unfold Within at hp; omega)

end Lantern.Proofs.ARM64.DbFindRoot
