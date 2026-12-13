import LanternProofs.RISCV64.lantern_committee_cache_init.Execution
import LanternReference.SaturatingSub

namespace Lantern.RISCV64.lantern_committee_cache_init

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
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

private def base (b : Nat) : Addr := addr (0x80000000 + b)
private def sp : Addr := 0x810f0000#64
private def ra (ret : Nat) : Addr := addr (0x80000000 + ret)
private def args (p : Preset) (f : Fork) : Args := ⟨p, f, 0x810f0100, 0x810f1000, 20088⟩
private def initialData : Lantern.Reference.Memory := writeWord (fun _ => 0) 0x810f1000 20088

/-- ELF addresses use the Sail RAM base as a uniform load bias. -/
def PlacementRange (b ret : Nat) : Prop :=
  b % 4 = 0 ∧ b + 88 ≤ 0x10f0000 - 32 ∧ ret % 2 = 0 ∧ ret < 0x80000000

def PlacementWitness (p : Preset) (f : Fork) (b ret : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args), e.base.toNat = 0x80000000 + b ∧ e.cpu.reg 1#5 = ra ret ∧
    a.preset = p ∧ a.fork = f ∧ spec.entry m a ∧ machine.admissible ⟨e⟩ m a

private def atOffset (p : Preset) (codeOffset i : Nat) : BitVec 8 :=
  if codeOffset ≤ i ∧ i < codeOffset + byteCount p then
    linkedByte p (i - codeOffset)
  else initialData (addr (0x80000000 + i))
private abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)
private def atOffsets (p : Preset) (off : Nat) (b : Bytes) : Prop :=
  ∀ i < 0x80000000, b.get? (0x80000000 + i) = some (atOffset p off i)

private def refMem (b : Bytes) : Lantern.Reference.Memory := fun q => (b.get? q.toNat).getD 0#8

private def cpu (off ret : Nat) (b : Bytes) : CPU :=
  { pc := base off, mem := refMem b
    regs := fun r => if r = 1#5 then ra ret else if r = 2#5 then sp else
      if r = 10#5 then 0x810f0100#64 else if r = 11#5 then 0x810f1000#64 else 0#64 }

private def sail (off ret : Nat) (b : Bytes) : SailMachine :=
  scalarStateInit (cpu off ret b).pc (cpu off ret b).reg b

private theorem withinRAM (q : Addr) (hq : ramWindowPred q 1 = true) :
    q.toNat = 0x80000000 + (q.toNat - 0x80000000) ∧ q.toNat - 0x80000000 < 0x80000000 := by
  have hw : RAMWindow q 1 := of_decide_eq_true hq
  obtain ⟨lo, hi⟩ := hw
  exact ⟨(Nat.add_sub_of_le lo).symm, by omega⟩

private theorem optionGet {α : Type} (x : Option α) (v d : α) (h : x = some v) :
    x = some (x.getD d) := by
  rw [h]
  rfl

private theorem present {p : Preset} {off : Nat} (b : Bytes) (hb : atOffsets p off b) (q : Addr)
    (hq : ramWindowPred q 1 = true) :
    b.get? q.toNat = some (atOffset p off (q.toNat - 0x80000000)) := by
  obtain ⟨he, hbound⟩ := withinRAM q hq
  exact (congrArg (fun q => b.get? q) he).trans (hb _ hbound)

private theorem sampleGet {p : Preset} {off : Nat} (b : Bytes) (hb : atOffsets p off b) (q : Addr) (hq : ramWindowPred q 1 = true) :
    b.get? q.toNat = some (refMem b q) :=
  optionGet (b.get? q.toNat) _ _ (present b hb q hq)

private theorem sampleRam {p : Preset} {off ret : Nat} (b : Bytes) (hb : atOffsets p off b) :
    StateAgrees ramWindowPred (sail off ret b) (cpu off ret b) :=
  ⟨scalarStateInit_regsAgree (cpu off ret b) b, sampleGet b hb⟩

private theorem imageSizeLe (p : Preset) : byteCount p ≤ 88 := by cases p <;> decide

private theorem sampleLoaded {p : Preset} {off : Nat} (b : Bytes) (hb : atOffsets p off b)
    (hi : off + 88 ≤ 0x10f0000 - 32) :
    CodeLoaded (base off) p (refMem b) := by
  intro i hlt
  have hsize := imageSizeLe p
  have ht : ((base off) + addr i).toNat = 0x80000000 + (off + i) := by
    rw [BitVec.toNat_add]
    change ((0x80000000 + off) % (2^64) + i % (2^64)) % (2^64) = _
    rw [Nat.mod_eq_of_lt (show 0x80000000 + off < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  change (b.get? ((base off) + addr i).toNat).getD 0#8 = _
  have hOffset : off + i < 0x80000000 := by omega
  have hIn : off ≤ off + i ∧ off + i < off + byteCount p :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩
  rw [ht, hb _ hOffset, atOffset, ite_eq_left hIn, Nat.add_sub_cancel_left]
  rfl

private def sample (off ret : Nat) (b : Bytes) : Env :=
  { sail := sail off ret b, cpu := cpu off ret b, base := base off, textBytes := 88, entryOffset := 0, bound := 32
    calleeName := fun _ => "", view := True, board := True, placed := True, imageRead := True
    canRead := ramWindowPred, canWrite := ramWindowPred, execRun := SailWalk }

private theorem capacityHeader {p : Preset} {off : Nat} (b : Bytes) (hb : atOffsets p off b)
    (hi : off + 88 ≤ 0x10f0000 - 32) :
    u64At (refMem b) 0x810f1000 = 20088 := by
  have hs : u64At initialData 0x810f1000 = 20088 := by decide
  rw [← hs]
  apply SaturatingSub.u64At_of_sameBytes
  intro j hj
  have eq : 0x80000000 + (0x10f1000 + j) = 0x810f1000 + j := by omega
  have hq : 0x10f1000 + j < 0x80000000 := by omega
  have none : ¬(off ≤ 0x10f1000 + j ∧ 0x10f1000 + j < off + byteCount p) := by
    have := imageSizeLe p
    omega
  unfold refMem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change 0x810f1000 + j < 2^64; omega), ← eq,
    hb _ hq, atOffset, ite_eq_right none]
  rfl

private theorem witness (p : Preset) (f : Fork) (off ret : Nat) (h : PlacementRange off ret)
    (b : Bytes) (hb : atOffsets p off b) : PlacementWitness p f off ret := by
  obtain ⟨algn, high, retEven, retRAM⟩ := h
  have hbase : (base off).toNat = 0x80000000 + off := by
    rw [base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hreturn : (ra ret).toNat = 0x80000000 + ret := by
    rw [ra, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨sample off ret b, refMem b, args p f, hbase, rfl, rfl, rfl, ?_, ?_⟩
  · change 0x810f0100 % 8 = 0 ∧ Fits 0x810f0100 8 ∧ 0x810f1000 % 8 = 0 ∧ 8 ≤ 20088 ∧
      Fits 0x810f1000 20088 ∧ Apart 0x810f1000 20088 0x810f0100 8 ∧
      u64At (refMem b) 0x810f1000 = 20088
    refine ⟨by decide, by unfold Fits; decide, by decide, by decide, by unfold Fits; decide,
      by unfold Apart; decide, capacityHeader b hb high⟩
  · refine ⟨?_, scalarStateInit_board _ _ _, sampleRam b hb, ?_, sampleLoaded b hb high, ?_, rfl, rfl, ?_, ?_⟩
    · refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl, by change base off = base off + 0; simp, ?_, ?_, ?_,
        by change 0x810f0000 % 16 = 0; decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change 2 ≤ 8; decide
      · intro i hi
        have hh : i < 2 := hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
      · intro q hq
        simp [argsList, args] at hq
        rcases hq with rfl | rfl <;> decide
      · change 0x80000000 + 32 ≤ 0x810f0000 ∧ 0x810f0000 ≤ 0x100000000
        decide
      · change (ra ret).toNat % 2 = 0
        rw [hreturn]
        omega
      · intro q hq
        change 0x810f0000 - 32 ≤ q.toNat ∧ q.toNat < 0x810f0000 at hq
        change ¬Within (base off).toNat 88 q ∧ ¬(Within 0x810f0100 8 q ∨ Within 0x810f1000 8 q) ∧ ¬Within 0x810f1000 20088 q
        rw [hbase]
        unfold Within
        omega
      · intro q hq
        change Within 0x810f1000 20088 q at hq
        change ¬Within (base off).toNat 88 q
        rw [hbase]
        unfold Within at *
        omega
      · intro q hq
        change 0x810f0000 - 32 ≤ q.toNat ∧ q.toNat < 0x810f0000 at hq
        have h : RAMWindow q 1 := by unfold RAMWindow; omega
        exact ⟨decide_eq_true h, decide_eq_true h⟩
      · intro q hq
        change Within 0x810f0100 8 q ∨ Within 0x810f1000 8 q at hq
        exact decide_eq_true (by rcases hq with hq | hq <;> unfold Within at hq <;> unfold RAMWindow <;> omega)
      · intro q hq
        change Within 0x810f1000 20088 q at hq
        have h : RAMWindow q 1 := by unfold Within at hq; unfold RAMWindow; omega
        exact ⟨decide_eq_true h, decide_eq_true h⟩
    · change RAMWindow (base off) 88
      unfold RAMWindow
      rw [hbase]
      omega
    · change (base off).toNat % 4 = 0
      rw [hbase]
      omega
    · change RAMWindow 0x810f0100#64 8; decide
    · change RAMWindow 0x810f1000#64 20088; decide

theorem nonVacuityAt (p : Preset) (f : Fork) (off ret : Nat) (h : PlacementRange off ret) :
    PlacementWitness p f off ret :=
  witness p f off ret h (putBytes ∅ 0x80000000 (atOffset p off) 0x80000000)
    (putBytes_hit ∅ 0x80000000 (atOffset p off) 0x80000000)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, _, he, ha⟩ := nonVacuityAt .minimal .phase0 0x172320 0x1347ca (by unfold PlacementRange; decide)
  exact ⟨⟨e⟩, m, a, he, ha⟩

end Lantern.RISCV64.lantern_committee_cache_init
