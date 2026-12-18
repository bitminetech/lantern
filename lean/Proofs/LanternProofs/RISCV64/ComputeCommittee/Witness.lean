import LanternProofs.RISCV64.ComputeCommittee.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.RISCV64.lantern_sha256_short (codeSize shaImageSize patchedCallerBytes)

private def witnessTextSize : Nat := 2696

private theorem patchedCallerBytes_length : (patchedCallerBytes witnessTextSize).length = codeSize := by
  decide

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
  (patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8 ++ (List.range 392).map (ShuffledIndex.linkedByte .mainnet) ++ List.replicate 584 0#8 ++ (List.range 308).map (linkedByte .mainnet) ++ List.replicate 4 0#8 ++ shaCodeBytes

theorem imageCodeBytes_length : imageCodeBytes.length = witnessTextSize := by
  simp only [imageCodeBytes, List.length_append, patchedCallerBytes_length,
    List.length_replicate, List.length_map, List.length_range, shaCodeBytes_length]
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
    rw [imageCodeBytes_length]; unfold witnessTextSize codeSize at *; omega
  have hi_c : i < (patchedCallerBytes witnessTextSize).length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.append_assoc, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[(shaOffset witnessTextSize) + j]! = Crypto.RISCV64.image[j]!.toBitVec := by
  have hpre : ((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8 ++ (List.range 392).map (ShuffledIndex.linkedByte .mainnet) ++ List.replicate 584 0#8 ++ (List.range 308).map (linkedByte .mainnet) ++ List.replicate 4 0#8).length = (shaOffset witnessTextSize) := by
    simp only [List.length_append, patchedCallerBytes_length, List.length_replicate, List.length_map, List.length_range]; rfl
  have hi_tot : (shaOffset witnessTextSize) + j < (((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8 ++ (List.range 392).map (ShuffledIndex.linkedByte .mainnet) ++ List.replicate 584 0#8 ++ (List.range 308).map (linkedByte .mainnet) ++ List.replicate 4 0#8) ++ shaCodeBytes).length := by
    change (shaOffset witnessTextSize) + j < imageCodeBytes.length
    rw [imageCodeBytes_length]; unfold shaOffset shaImageSize witnessTextSize at *; omega
  have hge : ((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8 ++ (List.range 392).map (ShuffledIndex.linkedByte .mainnet) ++ List.replicate 584 0#8 ++ (List.range 308).map (linkedByte .mainnet) ++ List.replicate 4 0#8).length ≤ (shaOffset witnessTextSize) + j := by rw [hpre]; omega
  change (((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8 ++ (List.range 392).map (ShuffledIndex.linkedByte .mainnet) ++ List.replicate 584 0#8 ++ (List.range 308).map (linkedByte .mainnet) ++ List.replicate 4 0#8) ++ shaCodeBytes)[(shaOffset witnessTextSize) + j]! = _
  rw [list_getElem!_eq _ _ hi_tot, List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes, List.getElem_map, Array.getElem_toList]
  have hj' : j < Crypto.RISCV64.image.size := by rw [sha_image_size]; exact hj
  rw [getElem!_pos Crypto.RISCV64.image j hj']

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64

private def nvArgs : Args :=
  ⟨.mainnet,0x82000000,0x84000000,0x86000000,0x83000000,0x81000000,0x85000000,32,8,32⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + witnessTextSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else if p.toNat = 0x81000000 then 8#8
  else if p.toNat = 0x82000000 then 32#8
  else if p.toNat = 0x82000008 then 24#8
  else if p.toNat = 0x82000010 then 1#8
  else if p.toNat = 0x83000000 then 1#8
  else if p.toNat = 0x85000000 then 32#8
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  ((((((fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes).insert 0x81000000 8#8).insert 0x82000000 32#8).insert 0x82000008 24#8).insert 0x82000010 1#8).insert 0x83000000 1#8).insert 0x85000000 32#8

private def nvCpu : CPU :=
  { pc := nvBase + addr 1040
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.input
      else if r = 11#5 then addr nvArgs.seed
      else if r = 12#5 then addr nvArgs.index
      else if r = 13#5 then addr nvArgs.count
      else if r = 14#5 then addr nvArgs.work
      else if r = 15#5 then addr nvArgs.out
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

  change nvSailMem[p.toNat]? = some (nvMem p)
  unfold nvSailMem
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases h0 : p.toNat = 0x81000000
  · simp [nvMem,h0,witnessTextSize]
  by_cases h1 : p.toNat = 0x82000000
  · simp [nvMem,h1,witnessTextSize]
  by_cases h2 : p.toNat = 0x82000008
  · simp [nvMem,h2,witnessTextSize]
  by_cases h3 : p.toNat = 0x82000010
  · simp [nvMem,h3,witnessTextSize]
  by_cases h4 : p.toNat = 0x83000000
  · simp [nvMem,h4,witnessTextSize]
  by_cases h5 : p.toNat = 0x85000000
  · simp [nvMem,h5,witnessTextSize]
  simp only [beq_iff_eq, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, ↓reduceIte]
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
    simp [nvMem, hk,h0,h1,h2,h3,h4,h5]

private theorem nvMem_codeLoaded : WitnessLoaded nvBase nvMem := by
  intro k hk
  have hts : witnessTextSize = 2696 := rfl
  have hk2696 : k < 2696 := hk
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
    rw [nvMem_codeLoaded j (by unfold witnessTextSize codeSize at *; omega)]
    exact imageCodeBytes_lt_codeSize j hj
  · intro j hj
    rw [nvMem_codeLoaded _ (by unfold witnessTextSize shaOffset shaImageSize at *; omega)]
    exact imageCodeBytes_sha j hj

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := witnessTextSize
    entryOffset := 1040
    bound := 928
    calleeName := fun a => if a == nvBase + 1352#64 then "crypto_sha256" else if a == nvBase then "lantern_sha256_short" else if a == nvBase + addr 64 then "lantern_compute_shuffled_index" else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase witnessTextSize
    imageRead := (CodeLoaded nvBase witnessTextSize nvCpu.mem ∧ ShuffledIndex.Placed .mainnet ramWindowPred (nvBase + addr 64) nvCpu.mem) ∧
      Placed .mainnet ramWindowPred (nvBase + addr 1040) nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := Walk nvBase (nvBase + 1352#64) witnessTextSize }


private theorem nvEnv_fix : fixed nvEnv .mainnet :=
  ⟨rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem nvChild : ShuffledIndex.Placed .mainnet ramWindowPred (nvBase + addr 64) nvMem := by
  refine ⟨by unfold RAMWindow;decide,rfl,?_,?_⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,nvMem_codeLoaded _ (by unfold witnessTextSize;omega)]
    have hi : 64+j < imageCodeBytes.length := by rw [imageCodeBytes_length]; unfold witnessTextSize;omega
    let pre := patchedCallerBytes witnessTextSize ++ List.replicate 4 0#8
    have hp : pre.length = 64 := by
      simp only [pre,List.length_append,patchedCallerBytes_length,List.length_replicate];rfl
    have hc : 64+j < (pre ++ (List.range 392).map (ShuffledIndex.linkedByte .mainnet)).length := by
      simp only [List.length_append,hp,List.length_map,List.length_range];omega
    rw [list_getElem!_eq _ _ hi]
    unfold imageCodeBytes at hi ⊢
    have lo : pre.length ≤ 64+j := by omega
    have hl : j < 392 := hj
    unfold pre at hc lo hp
    rw [List.getElem_append_left (by simp only [List.length_append,List.length_replicate,List.length_map,List.length_range,patchedCallerBytes_length,codeSize];omega),List.getElem_append_left (by simp only [List.length_append,List.length_replicate,List.length_map,List.length_range,patchedCallerBytes_length,codeSize];omega),List.getElem_append_left (by simp only [List.length_append,List.length_replicate,List.length_map,List.length_range,patchedCallerBytes_length,codeSize];omega),List.getElem_append_left hc,List.getElem_append_right lo]
    simp only [hp,Nat.add_sub_cancel_left,List.getElem_map,List.getElem_range]
  · intro p h
    change 0x80000040 ≤ p.toNat ∧ p.toNat < 0x80000040 + 392 at h
    rw [ramWindowPred,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩


private theorem nvPlaced : Placed .mainnet ramWindowPred (nvBase + addr 1040) nvMem := by
  refine ⟨by unfold RAMWindow;decide,rfl,?_,?_⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,nvMem_codeLoaded _ (by unfold witnessTextSize;omega)]
    have hi : 1040+j < imageCodeBytes.length := by rw [imageCodeBytes_length]; unfold witnessTextSize;omega
    let pre := patchedCallerBytes witnessTextSize ++ List.replicate 4 0#8 ++
      (List.range 392).map (ShuffledIndex.linkedByte .mainnet) ++ List.replicate 584 0#8
    have hp : pre.length = 1040 := by
      simp only [pre,List.length_append,patchedCallerBytes_length,List.length_replicate,List.length_map,List.length_range];rfl
    have hc : 1040+j < (pre ++ (List.range 308).map (linkedByte .mainnet)).length := by
      simp only [List.length_append,hp,List.length_map,List.length_range];omega
    rw [list_getElem!_eq _ _ hi]
    unfold imageCodeBytes at hi ⊢
    have lo : pre.length ≤ 1040+j := by omega
    have hl : j < 308 := hj
    unfold pre at hc lo hp
    rw [List.getElem_append_left (by simp only [List.length_append,List.length_replicate,List.length_map,List.length_range,patchedCallerBytes_length,codeSize];omega),List.getElem_append_left hc,List.getElem_append_right lo]
    simp only [hp,Nat.add_sub_cancel_left,List.getElem_map,List.getElem_range]
  · intro p h
    change 0x80000410 ≤ p.toNat ∧ p.toNat < 0x80000410 + 308 at h
    rw [ramWindowPred,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩


private theorem nvEntry : Entry nvMem nvArgs := by
  constructor <;> first | rfl | (simp only [nvArgs,Fits,Apart];decide)

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase witnessTextSize := by
    unfold RAMWindow nvBase witnessTextSize; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := ⟨⟨nvMemoryLoaded,nvChild⟩,nvPlaced⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
          change i < 6 at hi
          omega
        rcases hi6 with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList,nvArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 2696 := rfl
        have hbd : nvEnv.bound = 928 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · unfold Readable nvArgs Within; simp only; omega
        · unfold Writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 2696 := rfl
        unfold Writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 928 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        change Readable nvArgs p at hp
        unfold Readable nvArgs Within at hp; simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        change ramWindowPred p 1 = true
        rw [ramWindowPred, decide_eq_true_eq]; exact hw
      writePerm := fun p hp => by
        unfold Writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv,nvMem,nvArgs,nvEntry,nvAdm⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
