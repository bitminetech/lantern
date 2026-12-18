import LanternProofs.RISCV64.AppMetObs.Equal
import LanternProofs.MetricsObserve.WitnessBytes

noncomputable section

namespace Lantern.Proofs.RISCV64.AppMetObs

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Reference.MetricsObserve (readable writable limit BoundSet)
open lantern_metrics_observe (Relocated Match)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.MetricsObserve.WitnessBytes

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private def base : Addr := addr RV64Entry
private def wArgs : MetricsObserve.Args := ⟨.mainnet, 0x80200000, 0x80200070, 0x80200070, RV64Descriptor, RV64Limits, .default⟩
private def wRel : Relocated := ⟨0xfff15, 0xcd0, 0xfff15, 0xd0a⟩

private def outer : Addr := addr 0x80137f70
private def sample : Args := ⟨wArgs,base⟩

private def wMemory : Memory := fun p =>
  if RV64Entry ≤ p.toNat ∧ p.toNat < RV64Entry + 96 then RV64Code[p.toNat - RV64Entry]!.toBitVec
  else if RV64Descriptor ≤ p.toNat ∧ p.toNat < RV64Descriptor + 912 then tables[p.toNat - RV64Descriptor]!.toBitVec
  else if 0x80137f70 ≤ p.toNat ∧ p.toNat < 0x80137f70 + 18 then
    linkedByte (reloc outer sample) (p.toNat - 0x80137f70)
  else 0

private def wReads (p n : Nat) : Prop :=
  (RV64Entry ≤ p ∧ p + n ≤ RV64Entry + 96) ∨
  (RV64Descriptor ≤ p ∧ p + n ≤ RV64Descriptor + 912) ∨
  (0x80200000 ≤ p ∧ p + n ≤ 0x80200090) ∨
  (0x80137f70 ≤ p ∧ p + n ≤ 0x80137f70 + 20)

private instance (p n : Nat) : Decidable (wReads p n) := by
  unfold wReads
  infer_instance

private def wRead (p : Addr) (n : Nat) : Bool := decide (wReads p.toNat n)
private def wWrite (p : Addr) (n : Nat) : Bool := decide ((0x80200000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200070) ∨
  (0x80200080 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200090))

private theorem wRead_iff {p : Addr} {n : Nat} : wRead p n = true ↔ wReads p.toNat n :=
  Iff.of_eq decide_eq_true_eq

private def wAddresses : List Nat :=
  List.range' RV64Entry 96 ++ List.range' RV64Descriptor 912 ++ List.range' (0x80200000) 144 ++ List.range' 0x80137f70 20

private def wCpu : CPU := {
  pc := outer
  regs := fun i => if i = 1 then addr RV64Return else if i = 2 then 0x80200090
    else if i = 10 then addr wArgs.histogram else if i = 11 then addr wArgs.selector
    else if i = 12 then addr wArgs.value else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit outer wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := outer
  textBytes := 18
  entryOffset := 0
  bound := 16
  calleeName := fun _ => "lantern_metrics_observe"
  view := StateAgrees wRead wSail wCpu
  board := ScalarBoard wSail
  placed := Placed (reloc outer sample) wRead outer wMemory
  imageRead := ∀ q, Within outer.toNat 18 q → wRead q 1 = true
  canRead := wRead
  canWrite := wWrite
  execRun := Walk wRead false
}

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem wPairwise : wAddresses.Pairwise (fun x y => (x == y) = false) := by
  have he : RV64Entry = 0x8016d0d0 := rfl
  have hd : RV64Descriptor = 0x80081db8 := rfl
  rw [wAddresses, List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨⟨rangePairwise _ _, rangePairwise _ _, ?_⟩, rangePairwise _ _, ?_⟩,rangePairwise _ _,?_⟩
  all_goals
    intro x hx y hy
    simp only [List.mem_append, List.mem_range', he, hd] at hx hy
    apply Bool.eq_false_iff.mpr
    intro hxy
    have h := beq_iff_eq.mp hxy
    omega

private theorem wImage (q : Addr) (hq : Within base.toNat 96 q) : wRead q 1 = true := by
  change RV64Entry ≤ q.toNat ∧ q.toNat < RV64Entry + 96 at hq
  exact wRead_iff.mpr (Or.inl ⟨hq.1, by omega⟩)

private theorem wView : RAMAgrees wRead wMemory wSail := by
  intro p hp
  have h := wRead_iff.mp hp
  have hin : p.toNat ∈ wAddresses := by
    simp only [wAddresses, List.mem_append, List.mem_range']
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨p.toNat - RV64Entry, by omega, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p.toNat - RV64Descriptor, by omega, by omega⟩))
    · exact Or.inl (Or.inr ⟨p.toNat - 0x80200000, by omega, by omega⟩)
    · exact Or.inr ⟨p.toNat - 0x80137f70, by omega, by omega⟩
  have hkv : (p.toNat, wMemory p) ∈ wAddresses.map (fun q => (q, wMemory (addr q))) :=
    List.mem_map.mpr ⟨p.toNat, hin, by simp [addr]⟩
  have hpairs : (wAddresses.map (fun q => (q, wMemory (addr q)))).Pairwise
      (fun x y => (x.1 == y.1) = false) := by
    rw [List.pairwise_map]
    exact wPairwise
  change wRam[p.toNat]? = some (wMemory p)
  exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpairs hkv

private theorem wCode : lantern_metrics_observe.BytesLoaded wRel base wMemory := by
  intro i hi
  have hbase : base.toNat = RV64Entry := rfl
  have hbound : RV64Entry + 96 < 2 ^ 64 := by decide
  have hp : (base + addr i).toNat = RV64Entry + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hbase, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have finite : ∀ j : Fin 96, RV64Code[j.val]!.toBitVec = lantern_metrics_observe.linkedByte wRel j.val := by decide
  simp only [wMemory, hp, ite_eq_left (by omega : RV64Entry ≤ RV64Entry + i ∧ RV64Entry + i < RV64Entry + 96),
    Nat.add_sub_cancel_left]
  exact finite ⟨i, hi⟩

private theorem wData (p : Addr) (hp : readable wMemory wArgs p) : wRead p 1 = true := by
  apply wRead_iff.mpr
  unfold readable writable at hp
  rcases hp with h | h | h | h | h
  · change 0x80200000 ≤ p.toNat ∧ p.toNat < 0x80200070 at h
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · change 0x80200070 ≤ p.toNat ∧ p.toNat < 0x80200078 at h
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · change 0x80200070 ≤ p.toNat ∧ p.toNat < 0x80200078 at h
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · change RV64Descriptor ≤ p.toNat ∧ p.toNat < RV64Descriptor + 80 at h
    exact Or.inr (Or.inl (by omega))
  · change RV64Limits ≤ p.toNat ∧ p.toNat < RV64Limits + 832 at h
    have hl : RV64Limits = RV64Descriptor + 80 := rfl
    exact Or.inr (Or.inl (by omega))

private theorem wMatch : Match (nested wEnv sample wSail wCpu) wArgs wRel := by
  refine {
    variant := ⟨⟨none, .mainnet, none, 0⟩, by decide, rfl, rfl, rfl⟩
    offset := rfl
    size := rfl
    placement := by decide
    aligned := by decide
    view := rfl
    board := rfl
    imageRead := rfl
    dataRAM := ?_
    descriptorTarget := by decide
    limitsTarget := by decide
    load := ?_
    readOnlyTables := ?_
    walk := rfl }
  · intro q hq
    have h := wRead_iff.mp hq
    have he : RV64Entry = 0x8016d0d0 := rfl
    have hd : RV64Descriptor = 0x80081db8 := rfl
    change 0x80000000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x100000000
    rcases h with h | h | h | h <;> omega
  · intro i hi
    simp only [nested,wCpu,sample]
    exact wCode i hi
  · intro q hq
    change wWrite q 1 = false
    apply decide_eq_false
    have hd : RV64Descriptor = 0x80081db8 := rfl
    have hl : RV64Limits = 0x80081e08 := rfl
    change Within RV64Descriptor 80 q ∨ Within RV64Limits 832 q at hq
    unfold Within at hq
    rcases hq with h | h <;> omega

private theorem outerRead (q : Addr) (hq : Within outer.toNat 20 q) : wRead q 1 = true := by
  change 0x80137f70 ≤ q.toNat ∧ q.toNat < 0x80137f70 + 20 at hq
  exact wRead_iff.mpr (Or.inr (Or.inr (Or.inr (by omega))))

private theorem outerCode : BytesLoaded (reloc outer sample) outer wMemory := by
  intro i hi
  have hp : (outer + addr i).toNat = 0x80137f70 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show outer.toNat = 0x80137f70 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),Nat.mod_eq_of_lt (by omega)]
  simp only [wMemory,hp,RV64Entry,RV64Descriptor,Nat.add_sub_cancel_left]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, sample, ?_, ?_⟩
  · change Entry wMemory sample
    refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by decide, by unfold Fits; decide, by unfold Apart; decide, by unfold Apart; decide,
      by unfold Apart; decide, by unfold Apart; decide, by decide, ?_⟩
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro i hi
    have finite : ∀ j : Fin 11,
      u64At wMemory (limit wArgs j.val) = BoundSet.default.limits[j.val]'(by exact j.isLt) := by decide
    exact finite ⟨i, hi⟩
  · refine ⟨⟨by decide,rfl,⟨wRel,wMatch,by decide,by decide,wCode,wImage⟩,rfl,rfl,
        rfl,rfl,rfl,rfl,wMatch.dataRAM,rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree wCpu _, wView⟩
        placed := ⟨by decide, by decide, outerCode, outerRead⟩
        imageRead := fun q hq => outerRead q ⟨hq.1, Nat.lt_of_lt_of_le hq.2 (by decide)⟩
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
        readPerm := wData
        writePerm := ?_ },?_⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x80200090 - 16 ≤ q.toNat ∧ q.toNat < 0x80200090 at hq
      refine ⟨?_,?_,?_⟩
      · change ¬(0x80137f70 ≤ q.toNat ∧ q.toNat < 0x80137f70 + 18);omega
      · intro hr
        change readable wMemory wArgs q at hr
        simp only [readable,writable,wArgs,Within,MetricsObserve.descriptorBytes,
          MetricsObserve.limitsBytes,MetricsObserve.histogramBytes,RV64Descriptor,RV64Limits] at hr
        omega
      · change ¬(0x80200000 ≤ q.toNat ∧ q.toNat < 0x80200070);omega
    · intro q hq hn
      change 0x80200000 ≤ q.toNat ∧ q.toNat < 0x80200070 at hq
      change 0x80137f70 ≤ q.toNat ∧ q.toNat < 0x80137f70 + 18 at hn
      omega
    · intro q hq
      change 0x80200090 - 16 ≤ q.toNat ∧ q.toNat < 0x80200090 at hq
      exact ⟨wRead_iff.mpr (Or.inr (Or.inr (Or.inl (by omega)))),decide_eq_true (Or.inr (by omega))⟩
    · intro q hq
      have hRead := wData q (Or.inl hq)
      change 0x80200000 ≤ q.toNat ∧ q.toNat < 0x80200070 at hq
      exact ⟨hRead, decide_eq_true (Or.inl (by omega))⟩
    · intro q hq
      change 0x8016d0d0 ≤ q.toNat ∧ q.toNat < 0x8016d0d0 + 96 at hq
      change ¬(0x80200090 - 16 ≤ q.toNat ∧ q.toNat < 0x80200090) ∧
        ¬(0x80200000 ≤ q.toNat ∧ q.toNat < 0x80200070)
      omega

end Lantern.Proofs.RISCV64.AppMetObs
