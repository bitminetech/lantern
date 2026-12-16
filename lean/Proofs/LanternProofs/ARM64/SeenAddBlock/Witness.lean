import LanternProofs.ARM64.SeenAddBlock.Control

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


private def site : Site := ⟨0x500000⟩
private def base : BitVec 64 := 0x506000
private def sample : Args := ⟨.mainnet, 0x100000, 0x200000, 0x300000, 0x300008, 208, 112, 1, 208⟩

private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100028 then 112 else if p == 0x100030 then 1 else if p == 0x100060 then 208 else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x500000 then some (some Perm.rw,ram p)
      else if p.toNat < 0x501000 then (binary site.target (Lantern.ARM64.RootLookup.words)).cells p
      else (binary base (linkedArr base site.target)).cells p }

private def sampleEnv : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.seen)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.root)

  let s3 := s2.writeReg64 (argReg 2) (addr sample.payload)
  let s4 := s3.writeReg64 (argReg 3) (addr sample.slot)
  { state := { s4 with sp := 0x400000, pc := base, mem := wMem, status := .Running }
    base := base
    prog := Program.ofWords base (linkedWords base site.target)
    stackBytes := 112
    textBytes := 208
    entryOffset := 0
    mkEvent := mkEvent
    calleeName := fun _ => "lantern_seen_find_block" }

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
    (Program.ofWords site.target (Lantern.ARM64.RootLookup.words).toList).CodeLoaded wMem := by
  refine wLoaded_helper site.target _ 116 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied site.target i 116 hi (by decide)
  rw [show site.target.toNat = 5242880 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega)]
  rfl

private theorem loadedParent :
    (Program.ofWords base (linkedArr base site.target).toList).CodeLoaded wMem := by
  refine wLoaded_helper base _ 208 (by rfl) (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied base i 208 hi (by decide)
  rw [show base.toNat = 0x506000 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rfl

private theorem entry : Entry wMem.read8 sample := by
  constructor
  all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)

private theorem readRange (p : BitVec 64) (hp : Readable sample p) :
    0x100000 ≤ p.toNat ∧ p.toNat < 0x300010 := by
  change Within 0x100000 208 p ∨ Within 0x200000 32 p ∨ Within 0x300000 8 p ∨ Within 0x300008 8 p at hp
  unfold Within at hp;omega

private theorem wLayout : Layout sampleEnv sample site := by
  refine ⟨rfl,by unfold CallReach callImm;decide,rfl,by unfold Fits;decide,loaded0,?_⟩
  intro p hp
  change Within 0x500000 116 p at hp
  change ¬(0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000) ∧ ¬Within 0x506000 208 p
  unfold Within at hp ⊢;omega

theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,wMem.read8,sample,entry,?_,site,wLayout⟩
  refine ⟨⟨rfl,rfl,site.target,rfl⟩,rfl,?_⟩
  refine ⟨loadedParent,by change 0x506000 + 208 ≤ 2^64; decide,rfl,rfl,fun _ => rfl,
    by change 4 ≤ 8; decide,?_,?_,by change 0x400000 % 16 = 0; decide,rfl,by change 112 ≤ 0x400000; decide,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 4 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x200000,0x300000,0x300008] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    change 0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    change ¬Within 0x506000 208 p ∧ ¬Readable sample p ∧ ¬Writable wMem.read8 sample p
    exact ⟨by unfold Within; omega,fun x => by have := readRange p x; omega,fun w => by have := readRange p (.inl (entry.affected w)); omega⟩
  · intro p hp
    have range := readRange p (.inl (entry.affected hp))
    change ¬Within 0x506000 208 p
    unfold Within; omega
  · intro p hp
    change 0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    exact wPerm p (by omega)
  · intro p hp
    exact (wPerm p (by have := readRange p hp; omega)).1
  · intro p hp
    have range := readRange p (.inl (entry.affected hp))
    exact wPerm p (by omega)

end Lantern.Proofs.ARM64.SeenAddBlock
