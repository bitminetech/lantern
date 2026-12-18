import LanternProofs.RISCV64.StateCacheInit.Equal
noncomputable section
namespace Lantern.Proofs.RISCV64.StateCacheInit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_zero_deltas (csave crestore cimm cmove caddi wideAdd ret auipcInst jalrInst)
variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x80190120
private def wArgs : Args := ⟨.minimal,.phase0,0x80190300,0x80190800,0,0x80190400,8⟩
private def sampleWords : List Nat :=
  SrLayout.header wArgs.rows :: 0 :: 0 :: wArgs.rows.flatMap fun z =>
    [z.bias,z.shift,z.fixed,z.width,z.prior,z.limit]

private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = wArgs.cache then 8 else if q.toNat < wArgs.table then 0 else
    let i := q.toNat - wArgs.table
    BitVec.ofNat 8 (sampleWords[i/8]! / 2^(8*(i%8)))

private def wMemory : Memory := fun p =>
  if 0x80190000 ≤ p.toNat ∧ p.toNat < 0x80190000 + 244 then SrLayout.linkedByte (p.toNat - 0x80190000)
  else if 0x80190120 ≤ p.toNat ∧ p.toNat < 0x80190120 + 90 then
    linkedByte (reloc base wArgs) (p.toNat - 0x80190120)
  else sampleData p
private def wAddresses : List Nat := List.range' 0x80190000 (0x80193000 - 0x80190000)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x80190000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80193000)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80193010 else if i = 2 then 0x80193000
    else if i = 10 then addr wArgs.validators else if i = 11 then addr wArgs.cache else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 90
  entryOffset := 0
  bound := 48
  calleeName := fun _ => "lantern_sr_layout"
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed (reloc base wArgs) wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 90 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := Walk wPerm false
}

private theorem wImage (q : Addr) (hq : Within base.toNat 90 q) : wPerm q 1 = true := by
  change 0x80190120 ≤ q.toNat ∧ q.toNat < 0x80190120 + 90 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x80190000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80193000 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x80190000, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have inner : SrLayout.Placed wPerm (target wEnv) wMemory := by
    rw [show target wEnv = 0x80190000 by change 0x80190120#64 - 288 = 0x80190000;decide]
    refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi
      have hp : ((0x80190000:Addr) + addr i).toNat = 0x80190000 + i := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (0x80190000:Addr).toNat = 0x80190000 from rfl,
          Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega)]
      unfold wMemory;rw [hp,ite_eq_left (by omega : 0x80190000 ≤ 0x80190000 + i ∧ 0x80190000 + i < 0x80190000 + 244),Nat.add_sub_cancel_left]
    · intro q hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 244 at hq
      exact decide_eq_true (by omega)
  have hcode : ∀ i < 90, wMemory (base + addr i) = linkedByte (reloc base wArgs) i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x80190120 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x80190120 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory,hpc,show ¬0x80190120 + i < 0x80190000 + 244 by omega,
      show 0x80190120 + i < 0x80190120 + 90 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    refine ⟨?_,by decide,by unfold Fits;decide,⟨by decide,by decide +kernel⟩,
      by unfold Apart;decide,by unfold Apart;decide⟩
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | skip
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · refine ⟨⟨by decide,by decide,rfl,inner,rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, fun q hq => decide_eq_true (by
          change 0x80190120 ≤ q.toNat ∧ q.toNat < 0x80190120 + 92 at hq;omega)⟩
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
        writePerm := ?_ }, ?_, by decide, by decide, by decide⟩
    · have h : 0x80190000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80193000 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi;omega
    · intro q hq
      change 0x80193000 - 48 ≤ q.toNat ∧ q.toNat < 0x80193000 at hq
      change ¬(0x80190120 ≤ q.toNat ∧ q.toNat < 0x80190120+90) ∧
        ¬(((0x80190300 ≤ q.toNat ∧ q.toNat < 0x80190300 + 8) ∨
          (0x80190400 ≤ q.toNat ∧ q.toNat < 0x80190400 + 792)) ∨ (0x80190800 ≤ q.toNat ∧ q.toNat < 0x80190800+8)) ∧
          ¬(0x80190800 ≤ q.toNat ∧ q.toNat < 0x80190800+8)
      omega
    · intro q hq h
      change 0x80190800 ≤ q.toNat ∧ q.toNat < 0x80190800 + 8 at hq
      change 0x80190120 ≤ q.toNat ∧ q.toNat < 0x80190120 + 90 at h
      omega
    · intro q hq
      change 0x80193000 - 48 ≤ q.toNat ∧ q.toNat < 0x80193000 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h,h⟩
    · intro q hq
      change ((0x80190300 ≤ q.toNat ∧ q.toNat < 0x80190300 + 8) ∨
        (0x80190400 ≤ q.toNat ∧ q.toNat < 0x80190400 + 792)) ∨ (0x80190800 ≤ q.toNat ∧ q.toNat < 0x80190800+8) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80190800 ≤ q.toNat ∧ q.toNat < 0x80190800 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h,h⟩
    · intro q h
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 244 at h
      change ¬(0x80193000 - 48 ≤ q.toNat ∧ q.toNat < 0x80193000) ∧
        ¬(0x80190800 ≤ q.toNat ∧ q.toNat < 0x80190800 + 8)
      omega

end Lantern.Proofs.RISCV64.StateCacheInit
