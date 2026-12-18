import LanternProofs.RISCV64.lantern_sha256_at.Contract

/-! A loaded scalar Sail machine with a successful SHA-at input and independent buffers. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Sha256At
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

set_option maxRecDepth 16384

private def witnessTextSize : Nat := 1408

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

def shaCodeBytes : List (BitVec 8) :=
  Crypto.RISCV64.image.toList.map UInt8.toBitVec

private theorem sha_image_size : Crypto.RISCV64.image.size = shaImageSize := by decide

private theorem shaCodeBytes_length : shaCodeBytes.length = shaImageSize := by
  simp only [shaCodeBytes, List.length_map, Array.length_toList, sha_image_size]

def imageCodeBytes : List (BitVec 8) :=
  (patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8 ++ shaCodeBytes

theorem imageCodeBytes_length : imageCodeBytes.length = witnessTextSize := by
  simp only [imageCodeBytes, List.length_append, patchedCallerBytes_length,
    List.length_replicate, shaCodeBytes_length]
  rfl

def WitnessLoaded (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  ∀ j, j < witnessTextSize → mem (base + BitVec.ofNat 64 j) = imageCodeBytes[j]!

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem imageCodeBytes_lt_codeSize (i : Nat) (hi : i < codeSize) :
    imageCodeBytes[i]! = (patchedCallerBytes witnessTextSize)[i]! := by
  have hi_tot : i < imageCodeBytes.length := by
    rw [imageCodeBytes_length]; unfold witnessTextSize codeSize Linked.codeSize at *; omega
  have hi_c : i < (patchedCallerBytes witnessTextSize).length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.append_assoc, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[(shaOffset witnessTextSize) + j]! = Crypto.RISCV64.image[j]!.toBitVec := by
  have hpre : ((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8).length = (shaOffset witnessTextSize) := by
    simp only [List.length_append, patchedCallerBytes_length, List.length_replicate]; rfl
  have hi_tot : (shaOffset witnessTextSize) + j < (((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8) ++ shaCodeBytes).length := by
    change (shaOffset witnessTextSize) + j < imageCodeBytes.length
    rw [imageCodeBytes_length]; unfold shaOffset Linked.shaDelta shaImageSize witnessTextSize at *; omega
  have hge : ((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8).length ≤ (shaOffset witnessTextSize) + j := by rw [hpre]; omega
  change (((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8) ++ shaCodeBytes)[(shaOffset witnessTextSize) + j]! = _
  rw [list_getElem!_eq _ _ hi_tot, List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes, List.getElem_map, Array.getElem_toList]
  have hj' : j < Crypto.RISCV64.image.size := by rw [sha_image_size]; exact hj
  rw [getElem!_pos Crypto.RISCV64.image j hj']

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args :=
  { bytes := 0x81000018, lengthAddr := 0x81000100, header := 0x81000000,
    out := 0x82000000, length := 64 }

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + witnessTextSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else if p.toNat = 0x81000100 then 64#8 else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes).insert 0x81000100 64#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.bytes
      else if r = 11#5 then addr nvArgs.lengthAddr
      else if r = 12#5 then addr nvArgs.header
      else if r = 13#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  rw [ramWindowPred, decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  change ((fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes).insert 0x81000100 64#8)[p.toNat]? = some (nvMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases hp64 : p.toNat = 0x81000100
  · simp [nvMem, hp64, witnessTextSize]
  simp only [beq_iff_eq, Ne.symm hp64, ↓reduceIte]
  change (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes).get? p.toNat = some (nvMem p)
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + witnessTextSize
  · have hlen : p.toNat - 0x80000000 < imageCodeBytes.length := by
      rw [imageCodeBytes_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    simp only [hk, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq imageCodeBytes (p.toNat - 0x80000000) hlen).symm
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes p.toNat (by rw [imageCodeBytes_length]; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
    simp [nvMem, hk, hp64]

private theorem nvMem_codeLoaded : WitnessLoaded nvBase nvMem := by
  intro k hk
  have hts : witnessTextSize = 1408 := rfl
  have hk1408 : k < 1408 := hk
  have haddr : (nvBase + BitVec.ofNat 64 k).toNat = 0x80000000 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x80000000 ≤ 0x80000000 + k ∧ 0x80000000 + k < 0x80000000 + witnessTextSize := by omega
  dsimp only [nvMem]
  rw [haddr]
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem nvMemoryLoaded : CodeLoaded nvBase witnessTextSize nvMem := by
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    rw [nvMem_codeLoaded j (by unfold witnessTextSize codeSize Linked.codeSize at *; omega)]
    exact imageCodeBytes_lt_codeSize j hj
  · intro j hj
    rw [nvMem_codeLoaded _ (by unfold witnessTextSize shaOffset Linked.shaDelta shaImageSize at *; omega)]
    exact imageCodeBytes_sha j hj

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := witnessTextSize
    entryOffset := 0
    bound := 496
    calleeName := fun a => if a == nvBase + 64#64 then "crypto_sha256" else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase witnessTextSize
    imageRead := CodeLoaded nvBase witnessTextSize nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk nvBase (nvBase + 64#64) witnessTextSize }

private theorem nvEnv_fix : fixEnv nvEnv := by
  exact ⟨rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvCount : HoldsU64 nvMem nvArgs.lengthAddr 64 := by
  unfold HoldsU64 u64At readLE nvArgs nvMem witnessTextSize
  decide +kernel

private theorem nvEntry : spec.entry nvMem nvArgs := by
  change entry nvMem nvArgs
  refine ⟨by decide, by decide, by decide, by decide, by decide, by unfold Fits; decide,
    by decide, by unfold Fits; decide, nvCount, by unfold Apart; decide,
    by unfold Apart; decide, by unfold Apart; decide, ?_⟩
  intro _good
  unfold nvArgs byteListSize Fits Apart
  decide

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase witnessTextSize := by
    unfold RAMWindow nvBase witnessTextSize; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMemoryLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
          change i < [nvArgs.bytes, nvArgs.lengthAddr, nvArgs.header, nvArgs.out].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1408 := rfl
        have hbd : nvEnv.bound = 496 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · change ¬readable nvMem nvArgs p
          unfold readable nvArgs Within byteListSize; simp only; omega
        · unfold spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1408 := rfl
        unfold spec writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 496 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        change readable nvMem nvArgs p at hp
        unfold readable nvArgs Within byteListSize at hp; simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        change ramWindowPred p 1 = true
        rw [ramWindowPred, decide_eq_true_eq]; exact hw
      writePerm := fun p hp => by
        unfold spec writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem pairWitness : ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧
    a.bytes = a.header + 24 ∧ a.length = 64 ∧ Apart a.header 88 a.lengthAddr 8 :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm, rfl, rfl, by unfold Apart nvArgs; decide⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha, _⟩ := pairWitness
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.RISCV64.lantern_sha256_at

namespace Lantern.RISCV64.lantern_sha256_at

abbrev machine := Lantern.Proofs.RISCV64.lantern_sha256_at.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_sha256_at.stepBound

theorem equal : Lantern.Reference.Sha256At.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_sha256_at.equal

theorem publicTrace : Lantern.Reference.Sha256At.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_sha256_at.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Sha256At.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_sha256_at.nonVacuity

open Lantern.Proofs.RISCV64.Contract

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256At.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.Sha256At.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.Sha256At.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (publicInputs : ∀ p, Lantern.Reference.Sha256At.spec.readable m₁ a p →
       ¬Lantern.Reference.Sha256At.spec.secret m₁ a p → m₁ p = m₂ p)
    (exec₁ : ∃ trace, e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu trace ∧ pcs₁ = trace.map Event.pc)
    (exec₂ : ∃ trace, e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu trace ∧ pcs₂ = trace.map Event.pc) :
    pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_sha256_at.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    entry₁ entry₂ adm₁ adm₂ pub publicInputs exec₁ exec₂

end Lantern.RISCV64.lantern_sha256_at
