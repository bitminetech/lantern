import LanternProofs.RISCV64.lantern_committee_cache_size.Machine

namespace Lantern.RISCV64.lantern_committee_cache_size

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 16384

private def putBytes (mem : Std.ExtHashMap Nat (BitVec 8)) (start : Nat) (contents : Nat → BitVec 8) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => mem
  | n + 1 => (putBytes mem start contents n).insert (start + n) (contents n)

private theorem putBytes_hit (mem : Std.ExtHashMap Nat (BitVec 8)) (start : Nat)
    (contents : Nat → BitVec 8) (n i : Nat) (h : i < n) :
    (putBytes mem start contents n).get? (start + i) = some (contents i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [putBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases hi : i = n
    · subst i; simp
    · have hh : n ≠ i := Ne.symm hi
      simpa [hh, Std.ExtHashMap.get?_eq_getElem?] using ih (by omega)

private def base : Addr := 0x80172360#64
private def sp : Addr := 0x810f0000#64
private def ra : Addr := 0x8013479c#64
private def args : Args := ⟨.minimal, .phase0, 0x810f0100, 0x810f0110⟩
/-- The phase0 minimal ELF text is uniformly rebased by the Sail RAM base. -/
private def codeOffset : Nat := 0x172360
private def atOffset (i : Nat) : BitVec 8 :=
  if codeOffset ≤ i ∧ i < codeOffset + byteCount args.preset then
    linkedByte args.preset (i - codeOffset)
  else 0#8
private abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)
private def atOffsets (b : Bytes) : Prop :=
  ∀ i < 0x80000000, b.get? (0x80000000 + i) = some (atOffset i)

private def refMem (b : Bytes) : Lantern.Reference.Memory := fun q => (b.get? q.toNat).getD 0#8

private def cpu (b : Bytes) : CPU :=
  { pc := base, mem := refMem b
    regs := fun r => if r = 1#5 then ra else if r = 2#5 then sp else
      if r = 10#5 then addr args.validators else if r = 11#5 then addr args.size else 0#64 }

private def sail (b : Bytes) : SailMachine := scalarStateInit (cpu b).pc (cpu b).reg b

private theorem withinRAM (q : Addr) (hq : ramWindowPred q 1 = true) :
    q.toNat = 0x80000000 + (q.toNat - 0x80000000) ∧ q.toNat - 0x80000000 < 0x80000000 := by
  have hw : RAMWindow q 1 := of_decide_eq_true hq
  obtain ⟨lo, hi⟩ := hw
  exact ⟨(Nat.add_sub_of_le lo).symm, by omega⟩

private theorem optionGet {α : Type} (x : Option α) (v d : α) (h : x = some v) :
    x = some (x.getD d) := by
  rw [h]
  rfl

private theorem present (b : Bytes) (hb : atOffsets b) (q : Addr)
    (hq : ramWindowPred q 1 = true) :
    b.get? q.toNat = some (atOffset (q.toNat - 0x80000000)) := by
  obtain ⟨he, hbound⟩ := withinRAM q hq
  exact (congrArg (fun q => b.get? q) he).trans (hb _ hbound)

private theorem sampleGet (b : Bytes) (hb : atOffsets b) (q : Addr) (hq : ramWindowPred q 1 = true) :
    b.get? q.toNat = some (refMem b q) :=
  optionGet (b.get? q.toNat) _ _ (present b hb q hq)

private theorem sampleRam (b : Bytes) (hb : atOffsets b) :
    StateAgrees ramWindowPred (sail b) (cpu b) :=
  ⟨scalarStateInit_regsAgree (cpu b) b, sampleGet b hb⟩

private theorem sampleLoaded (b : Bytes) (hb : atOffsets b) :
    CodeLoaded base .minimal (refMem b) := by
  intro i hi
  have h44 : i < 44 := hi
  have ht : (base + BitVec.ofNat 64 i).toNat = 0x80000000 + (codeOffset + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x80000000 + codeOffset by decide,
      Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by change 0x80000000 + 0x172360 + i < 2^64; omega)]
    omega
  change (b.get? (base + BitVec.ofNat 64 i).toNat).getD 0#8 = _
  have hOffset : codeOffset + i < 0x80000000 := by change 0x172360 + i < 0x80000000; omega
  have hIn : codeOffset ≤ codeOffset + i ∧ codeOffset + i < codeOffset + byteCount args.preset :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  rw [ht, hb _ hOffset, atOffset, ite_eq_left hIn, Nat.add_sub_cancel_left]
  rfl

private def sample (b : Bytes) : Env :=
  { sail := sail b, cpu := cpu b, base := base, textBytes := 44, entryOffset := 0, bound := 32
    calleeName := fun _ => "", view := True, board := True, placed := True, imageRead := True
    canRead := ramWindowPred, canWrite := ramWindowPred, execRun := SailWalk }

private theorem witness (b : Bytes) (hb : atOffsets b) :
    ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sample b, refMem b, args, ?_, ?_⟩
  · change entry (refMem b) args
    unfold entry Fits Apart args
    decide
  · refine ⟨?_, scalarStateInit_board _ _ _, sampleRam b hb, ?_, sampleLoaded b hb, ?_, rfl, rfl, ?_, ?_⟩
    · refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl, rfl, ?_, ?_, ?_,
        by change 0x810f0000 % 16 = 0; decide, rfl, ?_, by change 0x8013479c % 2 = 0; decide, ?_, ?_, ?_, ?_, ?_⟩
      · decide
      · intro i hi
        have hh : i < 2 := hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
      · intro q hq
        simp [argsList, args] at hq
        rcases hq with rfl | rfl <;> decide
      · change 0x80000000 + 32 ≤ 0x810f0000 ∧ 0x810f0000 ≤ 0x100000000
        decide
      · intro q hq
        change 0x810f0000 - 32 ≤ q.toNat ∧ q.toNat < 0x810f0000 at hq
        change ¬Within 0x80172360 44 q ∧ ¬Within 0x810f0100 8 q ∧ ¬Within 0x810f0110 8 q
        unfold Within
        omega
      · intro q hq
        change Within 0x810f0110 8 q at hq
        change ¬Within 0x80172360 44 q
        unfold Within at *
        omega
      · intro q hq
        change 0x810f0000 - 32 ≤ q.toNat ∧ q.toNat < 0x810f0000 at hq
        have h : RAMWindow q 1 := by unfold RAMWindow; omega
        exact ⟨decide_eq_true h, decide_eq_true h⟩
      · intro q hq
        change Within 0x810f0100 8 q at hq
        exact decide_eq_true (by unfold Within at hq; unfold RAMWindow; omega)
      · intro q hq
        change Within 0x810f0110 8 q at hq
        have h : RAMWindow q 1 := by unfold Within at hq; unfold RAMWindow; omega
        exact ⟨decide_eq_true h, decide_eq_true h⟩
    · change RAMWindow base 44; decide
    · change 0x80172360 % 4 = 0; decide
    · decide
    · decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  witness (putBytes ∅ 0x80000000 atOffset 0x80000000)
    (putBytes_hit ∅ 0x80000000 atOffset 0x80000000)

end Lantern.RISCV64.lantern_committee_cache_size
