import LanternProofs.RISCV64.GetDomain.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.GetDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
open lantern_sha256_at.Steps (codeSize shaImageSize patchedCallerBytes patchedCallerBytes_length)

private def witnessTextSize : Nat := 1720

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
  (patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte ++ (List.range 132).map ComputeDomain.linkedByte ++ List.replicate 12 0#8 ++ (List.range 36).map linkedByte ++ List.replicate 4 0#8 ++ shaCodeBytes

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
    rw [imageCodeBytes_length]; unfold witnessTextSize codeSize lantern_sha256_at.Linked.codeSize at *; omega
  have hi_c : i < (patchedCallerBytes witnessTextSize).length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.append_assoc, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[(shaOffset witnessTextSize) + j]! = Crypto.RISCV64.image[j]!.toBitVec := by
  have hpre : ((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte ++ (List.range 132).map ComputeDomain.linkedByte ++ List.replicate 12 0#8 ++ (List.range 36).map linkedByte ++ List.replicate 4 0#8).length = (shaOffset witnessTextSize) := by
    simp only [List.length_append, patchedCallerBytes_length, List.length_replicate, List.length_map, List.length_range]; rfl
  have hi_tot : (shaOffset witnessTextSize) + j < (((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte ++ (List.range 132).map ComputeDomain.linkedByte ++ List.replicate 12 0#8 ++ (List.range 36).map linkedByte ++ List.replicate 4 0#8) ++ shaCodeBytes).length := by
    change (shaOffset witnessTextSize) + j < imageCodeBytes.length
    rw [imageCodeBytes_length]; unfold shaOffset lantern_sha256_at.Linked.shaDelta shaImageSize witnessTextSize at *; omega
  have hge : ((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte ++ (List.range 132).map ComputeDomain.linkedByte ++ List.replicate 12 0#8 ++ (List.range 36).map linkedByte ++ List.replicate 4 0#8).length ≤ (shaOffset witnessTextSize) + j := by rw [hpre]; omega
  change (((patchedCallerBytes witnessTextSize) ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte ++ (List.range 132).map ComputeDomain.linkedByte ++ List.replicate 12 0#8 ++ (List.range 36).map linkedByte ++ List.replicate 4 0#8) ++ shaCodeBytes)[(shaOffset witnessTextSize) + j]! = _
  rw [list_getElem!_eq _ _ hi_tot, List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes, List.getElem_map, Array.getElem_toList]
  have hj' : j < Crypto.RISCV64.image.size := by rw [sha_image_size]; exact hj
  rw [getElem!_pos Crypto.RISCV64.image j hj']

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args :=
  ⟨0x85000000,0x83000000,0x84000000,0x81000000,0x82000000,4096,1048576⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + witnessTextSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else if p.toNat = 0x81000002 then 16#8 else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes).insert 0x81000002 16#8

private def nvCpu : CPU :=
  { pc := nvBase + addr 336
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.state
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.kind
      else if r = 12#5 then addr nvArgs.epoch
      else if r = 13#5 then addr nvArgs.work
      else if r = 14#5 then addr nvArgs.out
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
  change ((fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes).insert 0x81000002 16#8)[p.toNat]? = some (nvMem p)
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases hp64 : p.toNat = 0x81000002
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
  have hts : witnessTextSize = 1720 := rfl
  have hk1720 : k < 1720 := hk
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
    rw [nvMem_codeLoaded j (by unfold witnessTextSize codeSize lantern_sha256_at.Linked.codeSize at *; omega)]
    exact imageCodeBytes_lt_codeSize j hj
  · intro j hj
    rw [nvMem_codeLoaded _ (by unfold witnessTextSize shaOffset lantern_sha256_at.Linked.shaDelta shaImageSize at *; omega)]
    exact imageCodeBytes_sha j hj

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := witnessTextSize
    entryOffset := 336
    bound := 560
    calleeName := fun a => if a == nvBase + 376#64 then "crypto_sha256" else
      if a == nvBase + addr 64 then "lantern_compute_fork_data_root" else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase witnessTextSize
    imageRead := CodeLoaded nvBase witnessTextSize nvCpu.mem ∧
      ForkDataRoot.Placed ramWindowPred (nvBase + addr 64) nvCpu.mem ∧
      ComputeDomain.Placed ramWindowPred (nvBase + addr 192) nvCpu.mem ∧
      Placed ramWindowPred (nvBase + addr 336) nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := ComputeDomain.Walk nvBase (nvBase + 376#64) witnessTextSize }


private theorem nvEnv_fix : fixed nvEnv :=
  ⟨rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem nvChild : ForkDataRoot.Placed ramWindowPred (nvBase + addr 64) nvMem := by
  refine ⟨by unfold RAMWindow;decide,rfl,?_,?_⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,nvMem_codeLoaded _ (by unfold witnessTextSize;omega)]
    have hi : 64+j < imageCodeBytes.length := by rw [imageCodeBytes_length]; unfold witnessTextSize;omega
    let pre := patchedCallerBytes witnessTextSize ++ List.replicate 8 0#8
    have hp : pre.length = 64 := by
      simp only [pre,List.length_append,patchedCallerBytes_length,List.length_replicate];rfl
    have hc : 64+j < (pre ++ (List.range 128).map ForkDataRoot.linkedByte).length := by
      simp only [List.length_append,hp,List.length_map,List.length_range];omega
    unfold imageCodeBytes at hi ⊢
    rw [List.append_assoc _ (List.replicate 4 0#8), List.append_assoc _ ((List.range 36).map linkedByte),
      List.append_assoc _ (List.replicate 12 0#8), List.append_assoc _ ((List.range 132).map ComputeDomain.linkedByte)] at hi ⊢
    rw [list_getElem!_eq _ _ hi]
    have lo : pre.length ≤ 64+j := by omega
    unfold pre at hc lo hp
    rw [List.getElem_append_left hc,List.getElem_append_right lo]
    simp only [hp,Nat.add_sub_cancel_left,List.getElem_map,List.getElem_range]
  · intro p h
    change 0x80000040 ≤ p.toNat ∧ p.toNat < 0x80000040 + 128 at h
    rw [ramWindowPred,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩

private theorem nvDomain : ComputeDomain.Placed ramWindowPred (nvBase + addr 192) nvMem := by
  refine ⟨by unfold RAMWindow;decide,rfl,?_,?_⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,nvMem_codeLoaded _ (by unfold witnessTextSize;omega)]
    have hi : 192+j < imageCodeBytes.length := by rw [imageCodeBytes_length]; unfold witnessTextSize;omega
    let pre := patchedCallerBytes witnessTextSize ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte
    have hp : pre.length = 192 := by
      simp only [pre,List.length_append,patchedCallerBytes_length,List.length_replicate,List.length_map,List.length_range];rfl
    have hc : 192+j < (pre ++ (List.range 132).map ComputeDomain.linkedByte).length := by
      simp only [List.length_append,hp,List.length_map,List.length_range];omega
    unfold imageCodeBytes at hi ⊢
    rw [List.append_assoc _ (List.replicate 4 0#8), List.append_assoc _ ((List.range 36).map linkedByte),
      List.append_assoc _ (List.replicate 12 0#8)] at hi ⊢
    rw [list_getElem!_eq _ _ hi]
    have lo : pre.length ≤ 192+j := by omega
    unfold pre at hc lo hp
    rw [List.getElem_append_left hc,List.getElem_append_right lo]
    simp only [hp,Nat.add_sub_cancel_left,List.getElem_map,List.getElem_range]
  · intro p h
    change 0x800000c0 ≤ p.toNat ∧ p.toNat < 0x800000c0 + 132 at h
    rw [ramWindowPred,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩

private theorem nvPlaced : Placed ramWindowPred (nvBase + addr 336) nvMem := by
  refine ⟨by unfold RAMWindow;decide,rfl,?_,?_⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,nvMem_codeLoaded _ (by unfold witnessTextSize;omega)]
    have hi : 336+j < imageCodeBytes.length := by rw [imageCodeBytes_length]; unfold witnessTextSize;omega
    let pre := patchedCallerBytes witnessTextSize ++ List.replicate 8 0#8 ++ (List.range 128).map ForkDataRoot.linkedByte ++
      (List.range 132).map ComputeDomain.linkedByte ++ List.replicate 12 0#8
    have hp : pre.length = 336 := by
      simp only [pre,List.length_append,patchedCallerBytes_length,List.length_replicate,List.length_map,List.length_range];rfl
    have hc : 336+j < (pre ++ (List.range 36).map linkedByte).length := by
      simp only [List.length_append,hp,List.length_map,List.length_range];omega
    unfold imageCodeBytes at hi ⊢
    rw [List.append_assoc _ (List.replicate 4 0#8)] at hi ⊢
    rw [list_getElem!_eq _ _ hi]
    have lo : pre.length ≤ 336+j := by omega
    unfold pre at hc lo hp
    rw [List.getElem_append_left hc,List.getElem_append_right lo]
    simp only [hp,Nat.add_sub_cancel_left,List.getElem_map,List.getElem_range]
  · intro p h
    change 0x80000150 ≤ p.toNat ∧ p.toNat < 0x80000150 + 36 at h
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
      imageRead := ⟨nvMemoryLoaded,nvChild,nvDomain,nvPlaced⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
          change i < [nvArgs.state, nvArgs.kind, nvArgs.epoch, nvArgs.work, nvArgs.out].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi4 with rfl | rfl | rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1720 := rfl
        have hbd : nvEnv.bound = 560 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · change ¬Readable nvArgs p
          unfold Readable nvArgs Within; simp only; omega
        · unfold spec Writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1720 := rfl
        unfold spec Writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 560 := rfl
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
        unfold spec Writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv,nvMem,nvArgs,nvEntry,nvAdm⟩

end Lantern.Proofs.RISCV64.GetDomain
