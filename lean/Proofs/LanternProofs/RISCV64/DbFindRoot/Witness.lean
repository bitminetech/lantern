import LanternProofs.RISCV64.DbFindRoot.Control

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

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

private def base : Addr := 0x8018f270
private def site : Site := ⟨0x8018f2b0,0,56⟩
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f400, 0x8018f500, 1, 72, 64, 0, 64⟩

private def wMemory : Memory := fun p =>
  if p.toNat < 0x8018f2b0 then site.byte (p.toNat - 0x8018f270)
  else if p.toNat < 0x8018f2b0 + 144 then DbFind.linkedByte (p.toNat - 0x8018f2b0)
  else if p = 0x8018f358 ∨ p = 0x8018f368 then 64 else if p = 0x8018f370 then 1 else 0

private def wWrite (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f340 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wAddresses : List Nat := List.range' 0x8018f270 (0x8018f580 - 0x8018f270)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f270 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.table else if i = 11 then addr wArgs.query
    else if i = 12 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 50
  entryOffset := 0
  bound := 32
  calleeName := fun _ => "lantern_db_find"
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)

  placed := RAMWindow base 52 ∧ base.toNat % 4 = 0 ∧ (∀ i < site.width, wMemory (base + addr i) = site.byte i)
  imageRead := ∀ q, Within base.toNat 52 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wWrite
  execRun := Walk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 52 q) : wPerm q 1 = true := by
  change 0x8018f270 ≤ q.toNat ∧ q.toNat < 0x8018f270 + 52 at hq
  exact decide_eq_true (by omega)

private theorem entry : Entry wMemory wArgs := by
  have empty (i) (hi : i < wArgs.count) : Lantern.Reference.DbFind.stored wMemory wArgs i = 0 := by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    decide +kernel
  refine ⟨?_,fun i hi ne => (ne (empty i hi)).elim⟩
  constructor
  all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | exact ⟨0,rfl⟩ |
    exact (fun i hi => by rw [empty i hi];exact Nat.zero_le _) | (decide +kernel)

private theorem layoutAt : Layout wEnv wArgs site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,by decide,rfl,by decide,by decide,?_,?_,?_,
    by decide,by decide,by decide⟩
  · intro q hq
    have h : 0x8018f270 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
    exact ⟨by omega,by omega⟩
  · intro q hq
    change Within 0x8018f2b0 144 q at hq
    change wPerm q 1 = true ∧ ¬(0x8018f580 - 32 ≤ q.toNat ∧ q.toNat < 0x8018f580) ∧
      ¬Within 0x8018f270 50 q ∧ ¬wWrite q 1 = true
    unfold Within at *
    simp only [wWrite,wPerm,decide_eq_true_eq];omega
  · intro i hi
    have hpc : (site.target + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.target.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
    change wMemory (site.target+addr i) = _
    simp [wMemory,hpc,show 0x8018f2b0 + i < 0x8018f2b0 + 144 by omega,show ¬0x8018f2b0 + i < 0x8018f2b0 by omega]
  · intro q hq
    have h : 0x8018f340 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
    exact ⟨by omega,by omega⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f270 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f270, by omega, by omega⟩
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
    change i < 50 at hi
    have hpc : (base + addr i).toNat = 0x8018f270 + i := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show base.toNat = 0x8018f270 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
    change wMemory (base + addr i) = _
    simp [wMemory,hpc,show 0x8018f270 + i < 0x8018f2b0 by omega]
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
    | 0 | 1 | 2 => rfl
    | _ + 3 => change _ < 3 at hi; omega
  · intro q hq
    change 0x8018f580 - 32 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
    change ¬Within 0x8018f270 50 q ∧ ¬((Within 0x8018f340 72 q ∨ Within 0x8018f400 32 q) ∨
      Within 0x8018f500 8 q) ∧ ¬Within 0x8018f500 8 q
    unfold Within;omega
  · intro q hq h
    change Within 0x8018f500 8 q at hq
    change Within 0x8018f270 50 q at h
    unfold Within at *;omega
  · intro q hq
    change 0x8018f580 - 32 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  · intro q hq
    change (Within 0x8018f340 72 q ∨ Within 0x8018f400 32 q) ∨ Within 0x8018f500 8 q at hq
    unfold Within at hq
    exact decide_eq_true (by omega)
  · intro q hq
    change Within 0x8018f500 8 q at hq
    unfold Within at hq
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩

end Lantern.Proofs.RISCV64.DbFindRoot
