import LanternProofs.RISCV64.SeenAddBlock.Control

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open Lantern.Reference (Memory)
private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f1d0
private def site : Site := ⟨0x8018f2b0,0,144⟩
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f440, 0x8018f500, 0x8018f508, 208, 112, 1, 208⟩

private def wMemory : Memory := fun p =>
  if p.toNat < 0x8018f2b0 then site.byte (p.toNat - 0x8018f1d0)
  else if p.toNat < 0x8018f2b0 + 112 then RootLookup.linkedByte (p.toNat - 0x8018f2b0)
  else if p = 0x8018f368 then 112 else if p = 0x8018f370 then 1 else if p = 0x8018f3a0 then 208 else 0

private def wWrite (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f340 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wAddresses : List Nat := List.range' 0x8018f1d0 (0x8018f580 - 0x8018f1d0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f1d0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.seen else if i = 11 then addr wArgs.root
    else if i = 12 then addr wArgs.payload else if i = 13 then addr wArgs.slot else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 222
  entryOffset := 0
  bound := 112
  calleeName := fun _ => "lantern_seen_find_block"
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)

  placed := RAMWindow base 224 ∧ base.toNat % 4 = 0 ∧ (∀ i < site.width, wMemory (base + addr i) = site.byte i)
  imageRead := ∀ q, Within base.toNat 224 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wWrite
  execRun := Walk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 224 q) : wPerm q 1 = true := by
  change 0x8018f1d0 ≤ q.toNat ∧ q.toNat < 0x8018f1d0 + 224 at hq
  exact decide_eq_true (by omega)

private theorem entry : Entry wMemory wArgs := by
  constructor
  all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)

private theorem layoutAt : Layout wEnv wArgs site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,by decide,rfl,by decide,by decide,?_,?_,?_,
    by decide,by decide,by decide,by decide⟩
  · intro q hq
    have h : 0x8018f1d0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
    exact ⟨by omega,by omega⟩
  · intro q hq
    change Within 0x8018f2b0 112 q at hq
    change wPerm q 1 = true ∧ ¬(0x8018f580 - 112 ≤ q.toNat ∧ q.toNat < 0x8018f580) ∧
      ¬Within 0x8018f1d0 222 q ∧ ¬wWrite q 1 = true
    unfold Within at *
    simp only [wWrite,wPerm,decide_eq_true_eq];omega
  · intro i hi
    have hpc : (site.target + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.target.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
    change wMemory (site.target+addr i) = _
    simp [wMemory,hpc,show 0x8018f2b0 + i < 0x8018f2b0 + 112 by omega,show ¬0x8018f2b0 + i < 0x8018f2b0 by omega]
  · intro q hq
    have h : 0x8018f340 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
    exact ⟨by omega,by omega⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f1d0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f1d0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv

  have hcode : Loaded wEnv site wCpu := by
    intro i hi
    change i < 222 at hi
    have hpc : (base + addr i).toNat = 0x8018f1d0 + i := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show base.toNat = 0x8018f1d0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
    change wMemory (base + addr i) = _
    simp [wMemory,hpc,show 0x8018f1d0 + i < 0x8018f2b0 by omega]
  refine ⟨wEnv,wMemory,wArgs,entry,?_,site,layoutAt⟩
  refine
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
  · intro i hi
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => change _ < 4 at hi; omega
  · intro q hq
    change 0x8018f580 - 112 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
    refine ⟨?_,?_,?_⟩
    · change ¬Within 0x8018f1d0 222 q
      unfold Within; omega
    · change ¬(Within 0x8018f340 208 q ∨ Within 0x8018f440 32 q ∨ Within 0x8018f500 8 q ∨ Within 0x8018f508 8 q)
      unfold Within; omega
    · intro w
      have hseen : Within 0x8018f340 208 q := entry.affected w
      unfold Within at hseen; omega
  · intro q hq h
    have hseen : Within 0x8018f340 208 q := entry.affected hq
    change Within 0x8018f1d0 222 q at h
    unfold Within at *;omega
  · intro q hq
    change 0x8018f580 - 112 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  · intro q hq
    change Within 0x8018f340 208 q ∨ Within 0x8018f440 32 q ∨ Within 0x8018f500 8 q ∨ Within 0x8018f508 8 q at hq
    unfold Within at hq
    exact decide_eq_true (by omega)
  · intro q hq
    have hseen : Within 0x8018f340 208 q := entry.affected hq
    unfold Within at hseen
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩

end Lantern.Proofs.RISCV64.SeenAddBlock
