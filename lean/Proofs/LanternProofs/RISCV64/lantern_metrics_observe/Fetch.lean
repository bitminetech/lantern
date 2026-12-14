import LanternProofs.RISCV64.lantern_metrics_observe.Decode

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_metrics_observe
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def half (p : Relocated) := halfAt (linkedByte p)
def word (p : Relocated) := wordAt (linkedByte p)
def BytesLoaded (r : Relocated) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 96, m (b + addr j) = linkedByte r j

structure Placed (r : Relocated) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 96
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded r b m
  mapped : ∀ q, Within b.toNat 96 q → canRead q 1 = true

theorem placedOf {e : Env} {a : Args} {m : Lantern.Reference.Memory} {r : Relocated}
    (hm : Match e a r) (h : Admissible (argsList a) 0 (readable m a) (writable m a) e m) :
    Placed r e.canRead e.base e.cpu.mem :=
  ⟨hm.placement, hm.aligned, hm.load, hm.imageRead ▸ h.imageRead⟩

theorem loaded_read2 {r : Relocated} {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded r base m) {off : Nat} (ho : off + 2 ≤ 96) :
    readValue m (base + addr off) 2 = half r off := by
  simp only [readValue, half, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {r : Relocated} {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded r base m) {off : Nat} (ho : off + 4 ≤ 96) :
    readValue m (base + addr off) 4 = word r off := by
  simp only [readValue_four, read32Mem, word, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {r : Relocated} {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed r canRead base m) {off : Nat} (ho : off < 96) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem bytePermissions {a : Addr} {n : Nat}
    (h : ∀ j < n, canRead (a + addr j) 1 = true) : canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · have hz := h 0 (by omega)
      simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using hz
    · intro j hj
      rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add]
      exact h (1 + j) (by omega)

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed r canRead base m) {off n : Nat} (hn : off + n ≤ 96) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed r canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 96)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 96 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half r off) = true) (decode : (ext_decode_compressed (half r off)).run m = .ok i m)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset hr
  have win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro ha
    apply (hpc ▸ hpl.window.offset ?_)
    rcases hroom with h | h
    · exact h
    · have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at ha
      rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
        beq_iff_eq] at ha
      exact (hn (by exact_mod_cast ha)).elim
  exact stepScalar_rvc m m' s agree b hpc2 win2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun align => hpc ▸ fetchSpan hpl (by
      rcases hroom with h | h
      · exact h
      · have hw := win4 align
        have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at align
        rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, beq_iff_eq] at align
        exact (hn (by exact_mod_cast align)).elim))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed r canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 96)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half r off) = false) (decode : (ext_decode (word r off)).run m = .ok i m)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset hr
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

theorem combineWord (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  have h1 := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := w) (len₂ := 8) (by decide : 24 = 16 + 8)
  have h2 := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := w) (len₂ := 16) (by decide : 16 = 8 + 8)
  have h3 := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
    (x := w) (len₂ := 24) (by decide : 8 = 0 + 8)
  change (w.extractLsb' 24 8).append (w.extractLsb' 16 8) = w.extractLsb' 16 16 at h1
  change (w.extractLsb' 16 16).append (w.extractLsb' 8 8) = w.extractLsb' 8 24 at h2
  change (w.extractLsb' 8 24).append (w.extractLsb' 0 8) = w.extractLsb' 0 32 at h3
  rw [h1, h2, h3]
  exact BitVec.extractLsb'_eq_self

theorem half0 (r : Relocated) : half r 0 = 0x618c#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half2 (r : Relocated) : half r 2 = 0x6210#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word4 (r : Relocated) : word r 4 = 0x53283#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half8 (r : Relocated) : half r 8 = 0x285#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word10 (r : Relocated) : word r 10 = 0x553023#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word14 (r : Relocated) : word r 14 = 0x853283#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half18 (r : Relocated) : half r 18 = 0x92b2#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word20 (r : Relocated) : word r 20 = 0x553423#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word32 (r : Relocated) : word r 32 = 0x459313#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half36 (r : Relocated) : half r 36 = 0x929a#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word38 (r : Relocated) : word r 38 = 0x2e303#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word42 (r : Relocated) : word r 42 = 0x82e383#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half54 (r : Relocated) : half r 54 = 0x392#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half56 (r : Relocated) : half r 56 = 0x9e1e#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half58 (r : Relocated) : half r 58 = 0x4e81#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word60 (r : Relocated) : word r 60 = 0x6ef963#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word64 (r : Relocated) : word r 64 = 0xe3f03#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word68 (r : Relocated) : word r 68 = 0xcf7563#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half72 (r : Relocated) : half r 72 = 0xe41#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half74 (r : Relocated) : half r 74 = 0xe85#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half76 (r : Relocated) : half r 76 = 0xbfc5#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half78 (r : Relocated) : half r 78 = 0xe8e#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half80 (r : Relocated) : half r 80 = 0x9eaa#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word82 (r : Relocated) : word r 82 = 0x10ebf03#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half86 (r : Relocated) : half r 86 = 0xf05#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word88 (r : Relocated) : word r 88 = 0x1eeb823#32 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half92 (r : Relocated) : half r 92 = 0x4501#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem half94 (r : Relocated) : half r 94 = 0x8082#16 := by
  simp only [half, word, halfAt, wordAt, Nat.reduceAdd, linkedByte]
  rfl

theorem word24 (r : Relocated) : word r 24 = descriptorHi r := by
  simp only [word, wordAt, Nat.reduceAdd, linkedByte]
  exact combineWord (descriptorHi r)

theorem word28 (r : Relocated) : word r 28 = descriptorLo r := by
  simp only [word, wordAt, Nat.reduceAdd, linkedByte]
  exact combineWord (descriptorLo r)

theorem word46 (r : Relocated) : word r 46 = limitsHi r := by
  simp only [word, wordAt, Nat.reduceAdd, linkedByte]
  exact combineWord (limitsHi r)

theorem word50 (r : Relocated) : word r 50 = limitsLo r := by
  simp only [word, wordAt, Nat.reduceAdd, linkedByte]
  exact combineWord (limitsLo r)

end Lantern.Proofs.RISCV64.lantern_metrics_observe
