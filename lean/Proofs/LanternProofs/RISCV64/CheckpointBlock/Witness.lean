import LanternProofs.RISCV64.CheckpointBlock.Equal


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8022add0
private def sample : Site := ⟨0x8022ad80,0#20,-98#12⟩
private def wArgs : Args := ⟨.minimal, .gloas, 0x80230000, 0x80232000, 0x80233000, 0x80234008, 2552, 1⟩
private def wMemory : Memory := fun p =>
  if 0x8022ad80 ≤ p.toNat ∧ p.toNat < 0x8022ad80 + 76 then Ancestor.linkedByte .minimalG (p.toNat - 0x8022ad80)
  else if 0x8022add0 ≤ p.toNat ∧ p.toNat < 0x8022add0 + 40 then
    linkedByte true sample.hi sample.lo (p.toNat - 0x8022add0)
  else if p.toNat = 0x80230000 then 248 else
  if p.toNat = 0x80230001 then 9 else
  if p.toNat = 0x80230108 then 176 else
  if p.toNat = 0x80230109 then 8 else
  if p.toNat = 0x80230110 then 1 else
  if p.toNat = 0x80230118 then 248 else
  if p.toNat = 0x80230119 then 9 else
  if p.toNat = 0x80232008 then 2 else
  if 0x80230900 ≤ p.toNat ∧ p.toNat < 0x80230908 then 255 else 0
private def wAddresses : List Nat := List.range' 0x8022ad80 (0x80234040 - 0x8022ad80)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8022ad80 ≤ p.toNat ∧ p.toNat + n ≤ 0x80234040)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80234050 else if i = 2 then 0x80234040
    else if i = 10 then addr wArgs.store else if i = 11 then addr wArgs.node
    else if i = 12 then addr wArgs.slot else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)

private def wWrite (p : Addr) (n : Nat) := decide (0x80234000 ≤ p.toNat ∧ p.toNat+n ≤ 0x80234040)
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 40
  entryOffset := 0
  bound := 32
  calleeName := fun _ => "lantern_ancestor"
  view := StateAgrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := RAMWindow base 42 ∧ base.toNat % 4 = 0 ∧
    ∀ i < 40, wMemory (base + addr i) = linkedByte true sample.hi sample.lo i
  imageRead := ∀ q, Within base.toNat 42 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wWrite
  execRun := Walk wPerm
}

private theorem sampleLayout : Layout true wEnv wArgs sample := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,by decide,rfl,?_,?_,by decide,by decide,by decide,by decide⟩
  · intro q hq
    have h : 0x8022ad80 ≤ q.toNat ∧ q.toNat+1 ≤ 0x80234040 := decide_eq_true_eq.mp hq
    exact ⟨by omega,by omega⟩
  · refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi
      have hp : (sample.callee + addr i).toNat = 0x8022ad80 + i := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,show sample.callee.toNat = 0x8022ad80 from rfl,
          Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
      change wMemory (sample.callee + addr i) = Ancestor.linkedByte .minimalG i
      simp [wMemory,hp,show 0x8022ad80 + i < 0x8022ad80 + 76 by omega]
    · intro q hq
      change 0x8022ad80 ≤ q.toNat ∧ q.toNat < 0x8022ad80+76 at hq
      exact decide_eq_true (by omega)
  · intro q hq
    change 0x8022ad80 ≤ q.toNat ∧ q.toNat < 0x8022ad80+76 at hq
    change ¬(0x80234040-32 ≤ q.toNat ∧ q.toNat < 0x80234040) ∧
      ¬(0x8022add0 ≤ q.toNat ∧ q.toNat < 0x8022add0+42) ∧ ¬wWrite q 1 = true
    simp only [wWrite,decide_eq_true_eq]
    omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8022ad80 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80234040 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8022ad80, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv

  have hcode : ∀ i < 40, wMemory (base + addr i) = linkedByte true sample.hi sample.lo i := by
    intro i hi
    have hp : (base + addr i).toNat = 0x8022add0 + i := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show base.toNat = 0x8022add0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
    simp [wMemory,hp,show ¬0x8022add0 + i < 0x8022ad80+76 by omega,
      show 0x8022add0 + i < 0x8022add0+40 by omega]
  have wImage : ∀ q, Within base.toNat 42 q → wPerm q 1 = true := by
    intro q hq
    change 0x8022add0 ≤ q.toNat ∧ q.toNat < 0x8022add0+42 at hq
    exact decide_eq_true (by omega)
  refine ⟨⟨wEnv,sample⟩, wMemory, wArgs, ?_, true, sampleLayout, ?_⟩
  · change Entry (wMemory) wArgs
    refine ⟨?_,by decide +kernel⟩
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  · refine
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
      change 0x80234040-32 ≤ q.toNat ∧ q.toNat < 0x80234040 at hq
      change ¬(0x8022add0 ≤ q.toNat ∧ q.toNat < 0x8022add0+40) ∧
        ¬(Within 0x80230000 2552 q ∨ Within 0x80232000 16 q ∨ Within 0x80233000 8 q) ∧
        ¬Within 0x80234008 16 q
      unfold Within;omega
    · intro q hq h
      change Within 0x80234008 16 q at hq
      change Within 0x8022add0 40 q at h
      unfold Within at hq h
      omega
    · intro q hq
      change 0x80234040-32 ≤ q.toNat ∧ q.toNat < 0x80234040 at hq
      exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
    · intro q hq
      change Within 0x80230000 2552 q ∨ Within 0x80232000 16 q ∨ Within 0x80233000 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Within 0x80234008 16 q at hq
      unfold Within at hq
      exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩

end Lantern.Proofs.RISCV64.CheckpointBlock
