import LanternProofs.RISCV64.lantern_zero_deltas.Context

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 100000

private inductive Path
  | ok | small | invalid
  deriving DecidableEq

private def nvBase : Addr := 0x80001000#64
private def nvCallee : Addr := 0x80001100#64
private def nvHi : BitVec 20 := 0#20
private def nvLo : BitVec 12 := 0x0d8#12
private def nvSp : Addr := 0x80003000#64

private def nvExtent : Path → Nat
  | .small => 8
  | _ => 32

private def nvArgs (k : Path) : Args := ⟨0x80002000, 0x80002008, nvExtent k⟩

private def nvCanRead (k : Path) (p : Addr) (n : Nat) : Bool :=
  decide ((0x80001000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80001040) ∨
    (0x80001100 ≤ p.toNat ∧ p.toNat + n ≤ 0x80001120) ∨
    (0x80002ff0 ≤ p.toNat ∧ p.toNat + n ≤ 0x80003000) ∨
    (0x80002000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80002008 + nvExtent k))

private def nvCanWrite (k : Path) (p : Addr) (n : Nat) : Bool :=
  decide ((0x80002ff0 ≤ p.toNat ∧ p.toNat + n ≤ 0x80003000) ∨
    (0x80002008 ≤ p.toNat ∧ p.toNat + n ≤ 0x80002008 + nvExtent k))

private def nvMem (k : Path) (p : Addr) : BitVec 8 :=
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001040 then
    (linkedByte nvHi nvLo (p.toNat - 0x80001000)).toBitVec
  else if 0x80001100 ≤ p.toNat ∧ p.toNat < 0x80001120 then
    Lantern.RISCV64.lantern_zero.linkedByte (p.toNat - 0x80001100)
  else if p.toNat = 0x80002000 then 1#8
  else if p.toNat = 0x80002005 ∧ k = .invalid then 2#8
  else if p.toNat = 0x80002008 then BitVec.ofNat 8 (nvExtent k)
  else if p.toNat < 0x80002010 then 0#8 else 0x7e#8

private def nvAddrs : List Nat :=
  List.range' 0x80001000 64 ++ List.range' 0x80001100 32 ++ List.range' 0x80002ff0 16 ++
    List.range' 0x80002000 40

private def nvInitMem (k : Path) : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem k (addr q)))

private def nvRegFn (r : Reg) : Addr :=
  if r = 1#5 then 0x80001200#64
  else if r = 2#5 then nvSp
  else if r = 10#5 then 0x80002000#64
  else if r = 11#5 then 0x80002008#64
  else 0#64

private def nvCpu (k : Path) : CPU := ⟨nvBase, nvRegFn, nvMem k⟩
private def nvSail (k : Path) : SailMachine := scalarStateInit (nvCpu k).pc (nvCpu k).reg (nvInitMem k)

private def nvEnv (k : Path) : Env where
  sail := nvSail k
  cpu := nvCpu k
  base := nvBase
  textBytes := 64
  entryOffset := 0
  bound := 16
  calleeName := fun _ => "lantern_zero"
  view := StateAgrees (nvCanRead k) (nvSail k) (nvCpu k)
  board := ScalarBoard (nvSail k)
  placed := ∀ i < 64, (nvCpu k).mem (nvBase + addr i) = (linkedByte nvHi nvLo i).toBitVec
  imageRead := ∀ p, Within 0x80001000 64 p → nvCanRead k p 1 = true
  canRead := nvCanRead k
  canWrite := nvCanWrite k
  execRun := Walk (nvCanRead k) false

private theorem nvExtentBound (k : Path) : nvExtent k ≤ 32 := by cases k <;> decide

private theorem nvRAM (k : Path) : RAMAgrees (nvCanRead k) (nvMem k) (nvSail k) := by
  intro p hp
  change (nvInitMem k).get? p.toNat = some (nvMem k p)
  have hnodup : (nvAddrs.map fun q => (q, nvMem k (addr q))).Pairwise
      (fun a b => (a.1 == b.1) = false) := by
    rw [List.pairwise_map]
    change List.Pairwise (fun a b => (a == b) = false) nvAddrs
    decide
  have hmem : p.toNat ∈ nvAddrs := by
    simp only [nvCanRead, decide_eq_true_eq] at hp
    simp only [nvAddrs, List.mem_append, List.mem_range'_1]
    have hsize := nvExtentBound k
    rcases hp with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h.1, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h.1, by omega⟩))
    · exact Or.inl (Or.inr ⟨h.1, by omega⟩)
    · exact Or.inr ⟨h.1, by omega⟩
  have hpair : (p.toNat, nvMem k (addr p.toNat)) ∈ nvAddrs.map (fun q => (q, nvMem k (addr q))) :=
    List.mem_map.mpr ⟨p.toNat, hmem, rfl⟩
  have hp_eq : addr p.toNat = p := by simp [addr]
  change (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem k (addr q))))[p.toNat]? = _
  rw [Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hnodup hpair, hp_eq]

private theorem nvMatch (k : Path) : Match (nvEnv k) nvCallee nvHi nvLo := by
  refine ⟨rfl,rfl,by change Placed nvBase nvCallee nvHi nvLo; unfold Placed; decide,rfl,rfl,rfl,rfl,?_,rfl,?_,?_,rfl⟩
  · intro p hp
    change nvCanRead k p 1 = true at hp
    simp only [nvCanRead, decide_eq_true_eq] at hp
    have hsize := nvExtentBound k
    rcases hp with h | h | h | h <;> exact ⟨by omega, by omega⟩
  · refine ⟨by decide, by decide, fun i hi' => ?_⟩
    have hi : i < 32 := hi'
    have hnat : (nvCallee + addr i).toNat = 0x80001100 + i := by
      simp [nvCallee, addr, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001100 + i < 2 ^ 64)]
    have hs : ¬(0x80001000 ≤ 0x80001100 + i ∧ 0x80001100 + i < 0x80001040) := by omega
    have hc : 0x80001100 ≤ 0x80001100 + i ∧ 0x80001100 + i < 0x80001120 := by omega
    change nvMem k (nvCallee + addr i) = _
    simp [nvMem, hnat, hs, hc]
  · intro p hp
    change 0x80001100 ≤ p.toNat ∧ p.toNat < 0x80001100 + 32 at hp
    change nvCanRead k p 1 = true ∧ nvCanWrite k p 1 = false
    simp only [nvCanRead, nvCanWrite, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨Or.inr (Or.inl ⟨hp.1, by omega⟩), by omega⟩

private theorem nvEntry (k : Path) : Entry (nvMem k) (nvArgs k) := by
  cases k <;> exact ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide, by decide, by decide,
    by unfold Apart; decide⟩

private theorem nvAdmit (k : Path) : Admit (nvEnv k) (nvMem k) (nvArgs k) := by
  refine
    { board := scalarStateInit_board (nvCpu k).pc (nvCpu k).reg (nvInitMem k)
      view := ⟨scalarStateInit_regsAgree (nvCpu k) (nvInitMem k), nvRAM k⟩
      placed := ?_
      imageRead := ?_
      memory := fun _ => rfl
      pc := rfl
      argCount := by change 2 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change 0x80003000 % 16 = 0; decide
      stackBound := rfl
      stackRAM := by change 0x80000000 + 16 ≤ 0x80003000 ∧ 0x80003000 ≤ 0x100000000; decide
      raEven := by change 0x80001200 % 2 = 0; decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
  · intro i hi
    have hnat : (nvBase + addr i).toNat = 0x80001000 + i := by
      simp [nvBase, addr, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hs : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001040 := by omega
    change nvMem k (nvBase + addr i) = _
    simp [nvMem, hnat, hs]
  · intro p hp
    change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 64 at hp
    simp only [nvCanRead, decide_eq_true_eq]
    exact Or.inl ⟨hp.1, by omega⟩
  · intro i hi
    change i < 2 at hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> rfl
  · intro x hx
    simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · intro p hs
    change 0x80002ff0 ≤ p.toNat ∧ p.toNat < 0x80003000 at hs
    have he := nvExtentBound k
    change ¬Within 0x80001000 64 p ∧
      ¬(Within 0x80002000 8 p ∨ Within 0x80002008 8 p) ∧ ¬Within 0x80002008 (nvExtent k) p
    unfold Within
    omega
  · intro p hp hi
    change Within 0x80002008 (nvExtent k) p at hp
    change Within 0x80001000 64 p at hi
    unfold Within at hp hi
    omega
  · intro p hp
    change 0x80002ff0 ≤ p.toNat ∧ p.toNat < 0x80003000 at hp
    change nvCanRead k p 1 = true ∧ nvCanWrite k p 1 = true
    simp only [nvCanRead, nvCanWrite, decide_eq_true_eq]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨hp.1, by omega⟩)), Or.inl ⟨hp.1, by omega⟩⟩
  · intro p hp
    change Within 0x80002000 8 p ∨ Within 0x80002008 8 p at hp
    change nvCanRead k p 1 = true
    simp only [nvCanRead, decide_eq_true_eq]
    have hs : 8 ≤ nvExtent k := by cases k <;> decide
    unfold Within at hp
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · intro p hp
    change Within 0x80002008 (nvExtent k) p at hp
    change nvCanRead k p 1 = true ∧ nvCanWrite k p 1 = true
    unfold Within at hp
    simp only [nvCanRead, nvCanWrite, decide_eq_true_eq]
    exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), Or.inr ⟨hp.1, by omega⟩⟩

theorem witnessPaths (s : Nat) (hs : s = 0 ∨ s = 1 ∨ s = 70) :
    ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = s := by
  rcases hs with rfl | rfl | rfl
  · exact ⟨nvEnv .ok, nvMem .ok, nvArgs .ok, nvEntry .ok, ⟨⟨nvCallee,nvHi,nvLo,nvMatch .ok⟩, nvAdmit .ok⟩, by decide⟩
  · exact ⟨nvEnv .small, nvMem .small, nvArgs .small, nvEntry .small, ⟨⟨nvCallee,nvHi,nvLo,nvMatch .small⟩, nvAdmit .small⟩, by decide⟩
  · exact ⟨nvEnv .invalid, nvMem .invalid, nvArgs .invalid, nvEntry .invalid,
      ⟨⟨nvCallee,nvHi,nvLo,nvMatch .invalid⟩, nvAdmit .invalid⟩, by decide⟩

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
