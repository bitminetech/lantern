import LanternProofs.RISCV64.lantern_merkle_add.Layout

/-! A concrete RAM placement of the actual unrelaxed ELF displacements. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'


/- The ordinary Linux RV64 mainnet binary linked with --no-relax locates
   Merkle 27456 bytes after the wrapper and crypto 789680 bytes after it.
   Move all three pieces together into the Sail board's physical RAM. -/
private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80100000#64
private def nvArgs : Args := ⟨0x91000000, 0x92000000⟩
private def nvCaller : Addr := nvBase + 27456#64
private def nvCrypto : Addr := nvBase + 789680#64
private def textSize : Nat := 791024

private def nvShortBytes := Lantern.RISCV64.lantern_sha256_short.patchedCallerBytes textSize
private def nvCallerBytes := linkedBytes (displacement nvCaller nvBase)
private def nvCryptoBytes := Crypto.RISCV64.image.toList.map UInt8.toBitVec

private theorem nvShortLength : nvShortBytes.length = 60 := by decide
private theorem nvCallerLength : nvCallerBytes.length = 272 := linkedBytes_length _
private theorem nvCryptoLength : nvCryptoBytes.length = 1344 := by decide

private def nvZeros : Std.ExtHashMap Nat (BitVec 8) := fillZeros ∅ 0x80000000 0x80000000

private def nvShortMem := fillBytes nvZeros 0x80000000 nvShortBytes
private def nvCallerMem := fillBytes nvShortMem 0x80006b40 nvCallerBytes
private def nvSailMem := fillBytes nvCallerMem 0x800c0cb0 nvCryptoBytes

attribute [local irreducible] fillZeros fillBytes nvZeros nvShortMem nvCallerMem nvSailMem
private def nvMem : Memory := fun p => (nvSailMem.get? p.toNat).getD 0#8

private theorem nvAddress {b : Addr} (bn : b.toNat < 0x100000000)
    (j : Nat) (hj : j < 1344) :
    (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def nvCpu : CPU :=
  { pc := nvCaller
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.tree
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.leaf
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  unfold ramWindowPred at hp; rw [decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  have inside (x : Option (BitVec 8)) (hn : x ≠ none) : x = some (x.getD 0#8) := by
    cases x with
    | none => exact False.elim (hn rfl)
    | some x => rfl
  unfold nvMem
  apply inside
  have lo := hp.1
  have hi := hp.2
  have range (k b : Nat) (bytes : List (BitVec 8)) (acc : Std.ExtHashMap Nat (BitVec 8))
      (hit : b ≤ k ∧ k < b + bytes.length) : (fillBytes acc b bytes).get? k ≠ none := by
    have eq := fillBytes_get?_hit acc b bytes (k - b) (by omega)
    rw [show b + (k - b) = k by omega] at eq
    rw [eq]; simp
  unfold nvSailMem
  by_cases crypt : 0x800c0cb0 ≤ p.toNat ∧ p.toNat < 0x800c0cb0 + nvCryptoBytes.length
  · exact range _ _ _ _ crypt
  rw [fillBytes_get?_miss _ _ _ _ (by omega)]
  unfold nvCallerMem
  by_cases call : 0x80006b40 ≤ p.toNat ∧ p.toNat < 0x80006b40 + nvCallerBytes.length
  · exact range _ _ _ _ call
  rw [fillBytes_get?_miss _ _ _ _ (by omega)]
  unfold nvShortMem
  by_cases short : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + nvShortBytes.length
  · exact range _ _ _ _ short
  rw [fillBytes_get?_miss _ _ _ _ (by omega)]
  unfold nvZeros
  rw [fillZeros_get? _ _ _ _ (by omega)]; simp

private theorem nvMem_codeLoaded : CallerLoaded nvCaller nvBase nvMem ∧
    Lantern.RISCV64.lantern_sha256_short.CodeLoaded nvBase textSize nvMem := by
  constructor
  · intro j hj
    change nvMem (nvCaller + BitVec.ofNat 64 j) = nvCallerBytes[j]!
    unfold nvMem nvSailMem
    rw [nvAddress (by decide) _ (by omega), show nvCaller.toNat = 0x80006b40 from rfl]
    rw [fillBytes_get?_miss _ _ _ _ (by omega)]
    unfold nvCallerMem
    rw [fillBytes_get?_hit _ _ _ _ (by rwa [nvCallerLength])]
    rw [getElem!_pos nvCallerBytes _ (by rwa [nvCallerLength])]
    rfl
  · refine ⟨by decide, ?_, ?_⟩
    · intro j hj
      change j < 60 at hj
      change nvMem (nvBase + BitVec.ofNat 64 j) = nvShortBytes[j]!
      unfold nvMem nvSailMem
      rw [nvAddress (by decide) _ (by omega), show nvBase.toNat = 0x80000000 from rfl]
      rw [fillBytes_get?_miss _ _ _ _ (by omega)]
      unfold nvCallerMem
      rw [fillBytes_get?_miss _ _ _ _ (by omega)]
      unfold nvShortMem
      rw [fillBytes_get?_hit _ _ _ _ (by rwa [nvShortLength])]
      rw [getElem!_pos nvShortBytes _ (by rwa [nvShortLength])]
      rfl
    · intro j hj
      change j < 1344 at hj
      change nvMem (nvBase + BitVec.ofNat 64 (789680 + j)) = Crypto.RISCV64.image[j]!.toBitVec
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      change nvMem (nvCrypto + BitVec.ofNat 64 j) = Crypto.RISCV64.image[j]!.toBitVec
      unfold nvMem nvSailMem
      rw [nvAddress (by decide) _ hj, show nvCrypto.toNat = 0x800c0cb0 from rfl]
      rw [fillBytes_get?_hit _ _ _ _ (by rwa [nvCryptoLength])]
      have hk : j < Crypto.RISCV64.image.size := by
        have hsize : Crypto.RISCV64.image.size = 1344 := by decide
        omega
      rw [getElem!_pos Crypto.RISCV64.image j hk]
      simp only [Option.getD_some, nvCryptoBytes, List.getElem_map, Array.getElem_toList]

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := textSize
    entryOffset := 27456
    bound := 832
    calleeName := fun a =>
      if a == nvBase then "lantern_sha256_short"
      else if a == nvCrypto then "crypto_sha256"
      else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase textSize
    imageRead := CallerLoaded nvCaller nvBase nvCpu.mem ∧
      Lantern.RISCV64.lantern_sha256_short.CodeLoaded nvBase textSize nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk textSize nvCrypto nvBase }

private theorem nvEnv_fix : HasLinkedCode nvEnv := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvEntry : spec.entry nvMem nvArgs := by
  unfold spec entry nvArgs Fits Apart TREE_BYTES MERKLE_DEPTH; decide

private theorem nvAdm : (Lantern.Proofs.RISCV64.Contract.machine spec argsList HasLinkedCode).admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase textSize := by
    unfold RAMWindow nvBase textSize; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMem_codeLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i = 0 ∨ i = 1 := by
          change i < [nvArgs.tree, nvArgs.leaf].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi2 with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, MerkleAdd.argsList, nvArgs,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 791024 := rfl
        have hbd : nvEnv.bound = 832 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · change ¬readable nvMem nvArgs p
          unfold readable nvArgs Within; unfold TREE_BYTES MERKLE_DEPTH; simp only; omega
        · change ¬writable nvMem nvArgs p
          unfold writable nvArgs Within; unfold TREE_BYTES MERKLE_DEPTH; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 791024 := rfl
        change writable nvMem nvArgs p at hp
        unfold writable nvArgs Within TREE_BYTES MERKLE_DEPTH at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 832 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        change readable nvMem nvArgs p at hp
        unfold readable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := by
          rcases hp with hl | hr
          · simp only [TREE_BYTES, MERKLE_DEPTH] at hl
            exact ⟨by omega, by omega⟩
          · exact ⟨by omega, by omega⟩
        change ramWindowPred p 1 = true
        unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
      writePerm := fun p hp => by
        change writable nvMem nvArgs p at hp
        unfold writable nvArgs Within TREE_BYTES MERKLE_DEPTH at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (Lantern.Proofs.RISCV64.Contract.machine spec argsList HasLinkedCode).admissible e m a :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm⟩

end Lantern.Proofs.RISCV64.lantern_merkle_add
