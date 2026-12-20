import LanternProofs.ARM64.StorePrune.Public

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune


set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
set_option linter.unusedSimpArgs false

private def start : BitVec 64 := 0x4ffe80
private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100000 then 240 else
  if p == 0x100001 then 10 else
  if p == 0x100108 then 176 else
  if p == 0x100109 then 8 else
  if p == 0x100110 then 1 else
  if p == 0x100118 then 240 else
  if p == 0x100119 then 10 else
  if p == 0x100900 then 255 else
  if p == 0x100901 then 255 else
  if p == 0x100902 then 255 else
  if p == 0x100903 then 255 else
  if p == 0x100904 then 255 else
  if p == 0x100905 then 255 else
  if p == 0x100906 then 255 else
  if p == 0x100907 then 255 else
  if p == 0x200000 then 32 else
  if p == 0x200002 then 16 else
  0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x4ffe80 then some (some Perm.rw,ram p)
      else (binary start (words .mainnet)).cells p }

private def sample : Args := ⟨.mainnet,0x100000,0x200000,2800,1048608,1,2800,0⟩

private def sampleEnv : Setup :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.store)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.scratch)
  ⟨start,.mainnet,{ s2 with sp := 0x4ff000, pc := start, mem := wMem, status := .Running }⟩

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


private theorem wPerm (p : BitVec 64) (hp : p.toNat < 0x4ffe80) :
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
    (Program.ofWords start (words .mainnet).toList).CodeLoaded wMem := by
  refine wLoaded_helper start _ 508 rfl (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied start i 508 hi (by decide)
  rw [show start.toNat = 0x4ffe80 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rfl

private theorem validEntry : Entry wMem.read8 sample := by
  refine ⟨by unfold Fits;decide, by unfold Fits;decide, rfl,rfl,by unfold Apart;decide,
    by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,?_,?_⟩
  · intro i hi
    have : i = 0 := by change i < 1 at hi;omega
    subst i
    exact Or.inl rfl
  · intro i hi
    have : i = 0 := by change i < 1 at hi;omega
    subst i
    exact Or.inr (by decide)

private theorem bounds (p : Reference.Address) (hp : Readable sample p ∨ Writable sample p) :
    p.toNat < 0x400000 := by
  simp only [sample,Readable,Writable,Changed,base,fixed,StoreSize.fixedBytes,stride,
    StoreSize.stride_mainnet,Within,table,boundary,required,Nat.not_lt_zero,false_and,exists_false,or_false] at hp
  omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,wMem.read8,sample,validEntry,rfl,?_,?_,?_⟩
  · refine ⟨loadedParent,by change 0x4ffe80+508 ≤ 2^64;decide,rfl,rfl,fun _ => rfl,
      by decide,?_,?_,by change 0x4ff000 % 16 = 0;decide,rfl,by decide,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < 2 at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl <;> rfl
    · intro z hz
      change z ∈ [0x100000,0x200000] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      omega
    · intro p hp
      change 0x4ff000 - 96 ≤ p.toNat ∧ p.toNat < 0x4ff000 at hp
      refine ⟨?_,fun h => ?_,fun h => ?_⟩
      · change ¬Within 0x4ffe80 508 p
        unfold Within;omega
      · have := bounds p (.inl h);omega
      · have := bounds p (.inr h);omega
    · intro p hp
      have := bounds p (.inr hp)
      change ¬Within 0x4ffe80 508 p
      unfold Within;omega
    · intro p hp
      change 0x4ff000 - 96 ≤ p.toNat ∧ p.toNat < 0x4ff000 at hp
      exact wPerm p (by omega)
    · intro p hp
      have := bounds p (.inl hp)
      exact (wPerm p (by omega)).1
    · intro p hp
      have := bounds p (.inr hp)
      exact wPerm p (by omega)
  · intro p hp
    change Within 0x200000 1048608 p at hp
    change ¬(0x4ff000 - 96 ≤ p.toNat ∧ p.toNat < 0x4ff000) ∧ ¬Within 0x4ffe80 508 p
    unfold Within at *;omega
  · intro p hp
    change Within 0x100000 2800 p at hp
    change ¬Within 0x4ffe80 508 p
    unfold Within at *;omega

end Lantern.Proofs.ARM64.StorePrune
