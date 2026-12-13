import LanternProofs.RISCV64.lantern_zero_deltas.Execution

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

abbrev pcAt (e : Env) (i : Nat) := e.base + addr i
abbrev BytesLoaded (e : Env) (hi : BitVec 20) (lo : BitVec 12) (s : CPU) :=
  ∀ i < 64, s.mem (pcAt e i) = (linkedByte hi lo i).toBitVec

theorem pcArithmetic {e : Env} {c : Lantern.Models.RISCV64.Addr} {hi lo} (hm : Match e c hi lo) {i : Nat} (hoff : i < 64) :
    (pcAt e i).toNat = e.base.toNat + i := by
  have h := hm.placement.2.2.2.2.1
  rw [BitVec.toNat_add, show (addr i).toNat = i from Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem pcEven {e : Env} {c : Lantern.Models.RISCV64.Addr} {hi lo} (hm : Match e c hi lo) {i : Nat}
    (hoff : i < 64) (hmod : i % 2 = 0) : (pcAt e i).toNat % 2 = 0 := by
  rw [pcArithmetic hm hoff]
  have h := hm.placement.2.1
  omega

theorem pcSpan {e : Env} {c : Lantern.Models.RISCV64.Addr} {hi lo} (hm : Match e c hi lo) {i n : Nat}
    (hfit : i + n ≤ 64) :
    RAMWindow (pcAt e i) n := by
  have hr : RAMWindow e.base 64 := ⟨hm.placement.2.2.2.1, hm.placement.2.2.2.2.1⟩
  exact hr.offset hfit

theorem canReadBytes (canRead : Lantern.Models.RISCV64.Addr → Nat → Bool) (p : Lantern.Models.RISCV64.Addr) (n : Nat)
    (h : ∀ i < n, canRead (p + addr i) 1 = true) : canReadSpan canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hp : canRead p 1 = true := by
      have h' := h 0 (by omega)
      rwa [show addr 0 = 0#64 from rfl, BitVec.add_zero] at h'
    simp only [canReadSpan, hp, Bool.true_and]
    apply ih
    intro i hi
    change canRead (p + addr 1 + addr i) 1 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (1 + i) (by omega)

theorem readCodeSpan {e : Env} {c : Lantern.Models.RISCV64.Addr} {hi lo} (hm : Match e c hi lo) {i n : Nat}
    (hread : ∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true)
    (hfit : i + n ≤ 64) : canReadSpan e.canRead (pcAt e i) n = true := by
  apply canReadBytes
  intro j hj
  rw [pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply hread
  change Within e.base.toNat 64 (pcAt e (i + j))
  unfold Within
  rw [pcArithmetic hm (by omega)]
  omega

theorem readCodeWord {e : Env} {hi lo} {i : Nat} {s : CPU}
    (hl : BytesLoaded e hi lo s) (hf : i + 4 ≤ 64) :
    readValue s.mem (pcAt e i) 4 = word hi lo i := by
  rw [readValue_code_4 s e.base 64 _ i (by omega) hl]
  change BitVec.append
    (BitVec.append (BitVec.append (linkedByte hi lo (i+3)).toBitVec (linkedByte hi lo (i+2)).toBitVec)
      (linkedByte hi lo (i+1)).toBitVec) (linkedByte hi lo i).toBitVec =
    BitVec.append (BitVec.append (linkedByte hi lo (i+3)).toBitVec (linkedByte hi lo (i+2)).toBitVec)
      (BitVec.append (linkedByte hi lo (i+1)).toBitVec (linkedByte hi lo i).toBitVec)
  exact BitVec.append_assoc

theorem compressedStep {e : Env} {c : Lantern.Models.RISCV64.Addr} {hi lo} (hm : Match e c hi lo)
    (hread : ∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true)
    {s : CPU} {m m' : SailMachine} (hb : ScalarBoard m) (ha : StateAgrees e.canRead m s)
    {i : Nat} (hp : s.pc = pcAt e i) (hfit : i + 2 ≤ 64) (hmod : i % 2 = 0)
    (hl : BytesLoaded e hi lo s) {hw : BitVec 16} (hc : half hi lo i = hw)
    (isShort : isRVC hw = true) {ins : instruction}
    (hd : (ext_decode_compressed hw).run m = .ok ins m)
    (hr : (retireScalar 2 ins).run m = .ok true m') :
    stepScalar.run m = .ok (some ins) m' := by
  have h4 (h : is_aligned_vaddr (.Virtaddr (pcAt e i)) 4 = true) : i + 4 ≤ 64 := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq, pcArithmetic hm (i := i) (by omega)] at h
    have hh : (Int.ofNat (e.base.toNat + i)).tmod (Int.ofNat 4) = Int.ofNat ((e.base.toNat + i) % 4) :=
      (Int.ofNat_tmod _ _).symm
    change (Int.ofNat (e.base.toNat + i)).tmod (Int.ofNat 4) = 0 at h
    rw [hh] at h
    have hsum : (e.base.toNat + i) % 4 = 0 := Int.ofNat.inj h
    have ha := hm.placement.2.1
    omega
  have hre : readValue s.mem s.pc 2 = hw := by
    rw [hp, readValue_code_2 s e.base 64 _ i (by omega) hl]
    exact hc
  refine stepScalar_rvc m m' s ha hb ?_ ?_ ?_ ?_ ?_ hw hre isShort ins hd hr
  · rw [hp]; exact pcEven hm (by omega) hmod
  · rw [hp]; exact pcSpan hm hfit
  · rw [hp]; exact fun h => pcSpan hm (h4 h)
  · rw [hp]; exact fun _ => readCodeSpan hm hread hfit
  · rw [hp]; exact fun h => readCodeSpan hm hread (h4 h)

theorem baseStep {e : Env} {c : Lantern.Models.RISCV64.Addr} {hi lo} (hm : Match e c hi lo)
    (hread : ∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true)
    {s : CPU} {m m' : SailMachine} (hb : ScalarBoard m) (ha : StateAgrees e.canRead m s)
    {i : Nat} (hp : s.pc = pcAt e i) (hfit : i + 4 ≤ 64) (hmod : i % 2 = 0)
    (hl : BytesLoaded e hi lo s) {hw : BitVec 32} (hc : word hi lo i = hw)
    (isWide : isRVC (half hi lo i) = false) {ins : instruction}
    (hd : (ext_decode hw).run m = .ok ins m)
    (hr : (retireScalar 4 ins).run m = .ok true m') :
    stepScalar.run m = .ok (some ins) m' := by
  have hre : readValue s.mem s.pc 4 = hw := by
    rw [hp, readCodeWord hl hfit]
    exact hc
  have hw' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hp, readValue_code_2 s e.base 64 _ i (by omega) hl]
    exact isWide
  refine stepScalar_base m m' s ha hb ?_ ?_ ?_ ?_ ?_ hw hre hw' ins hd hr
  · rw [hp]; exact pcEven hm (by omega) hmod
  · rw [hp]; exact pcSpan hm hfit
  · rw [hp]; exact fun _ => readCodeSpan hm hread hfit
  · rw [hp]; exact fun _ => readCodeSpan hm hread (show i + 2 ≤ 64 by omega)
  · rw [hp, pcAt, show 2#64 = addr 2 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fun _ => readCodeSpan hm hread (show i + 2 + 2 ≤ 64 by omega)

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
