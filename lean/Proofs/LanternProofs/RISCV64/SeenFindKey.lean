import LanternProofs.RISCV64.SeenFindKey.Agreement

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

private theorem vacant (m : Lantern.Reference.Memory) (a : Args)
    (geom : SeenKeyRoom.SeenGeometry m a.seen a.extent)
    (hk : Fits a.key 32) (al : a.key % 8 = 0) (out : Fits a.out 8 ∧ a.out % 8 = 0 ∧
      Apart a.out 8 a.seen a.extent ∧ Apart a.out 8 a.key 32)
    (hc : count m a = 0) (hs : slots m a = 2)
    (z0 : u32At m (table m a + 0*4) = 0) (z1 : u32At m (table m a + 1*4) = 0) :
    Entry .find m a := by
  have empty (h) : pos m a h = 0 := by
    have b : (slot m a h).toNat ≤ 1 := by
      rw [slot,BitVec.toNat_and,mask,hs]
      exact Nat.and_le_right
    have b' : (slot m a h).toNat = 0 ∨ (slot m a h).toNat = 1 := by omega
    unfold pos cell
    rcases b' with eq|eq
    · rw [eq];exact z0
    · rw [eq];exact z1
  refine ⟨geom,hk,al,fun _ => out,by simp,by omega,?_,?_,?_⟩
  · intro h;rw [empty];exact Nat.zero_le _
  · intro h;exact ⟨0,h,.zero h,empty h,by omega⟩
  · intro i hi;omega

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.minimal, 0x80190000, 152, 0x80191000, 0x80192000⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 146 then linkedByte .minimal (p.toNat - 0x8018f280)
  else if p.toNat = 0x80190000 then 152
  else if p.toNat = 0x80190008 then 120
  else if p.toNat = 0x80190018 then 152
  else if p.toNat = 0x80190028 then 152
  else if p.toNat = 0x80190038 then 152
  else if p.toNat = 0x80190050 then 112
  else if p.toNat = 0x80190058 then 2
  else if p.toNat = 0x80190060 then 152
  else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.seen else if i = 11 then addr wArgs.key else if i = 12 then addr wArgs.out
    else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 146
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 148 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 148 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 148 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 146, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 146 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry .find (wMemory) wArgs
    apply vacant
    · constructor
      all_goals try unfold Fits
      all_goals decide +kernel
    all_goals try unfold Fits
    all_goals try unfold Apart
    all_goals decide +kernel
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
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
        writePerm := ?_ }, by decide, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega

    · intro q hq hi
      change Writable .find wArgs q at hq
      change Within 0x80192000 8 q at hq
      change Within 0x8018f280 146 q at hi
      unfold Within at *
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Readable wArgs q at hq
      change Within 0x80190000 152 q ∨ Within 0x80191000 32 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable .find wArgs q at hq
      change Within 0x80192000 8 q at hq
      unfold Within at hq
      constructor <;> exact decide_eq_true (by omega)

end Lantern.Proofs.RISCV64.SeenFindKey

namespace Lantern.RISCV64.SeenFindKey

abbrev machine := Lantern.Proofs.RISCV64.SeenFindKey.machine
abbrev stepBound := Lantern.Proofs.RISCV64.SeenFindKey.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.SeenFindKey.controlExecution
export Lantern.Proofs.RISCV64.SeenFindKey (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.SeenFindKey
