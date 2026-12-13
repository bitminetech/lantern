import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.State

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

abbrev half (p : Preset) (off : Nat) := halfAt (linkedByte p) off
abbrev word (p : Preset) (off : Nat) := wordAt (linkedByte p) off

theorem bodyFits (p : Preset) : bodySize p ≤ fetchBytes p := by
  cases p <;> decide

theorem loaded_read2 {p : Preset} {m : Lantern.Reference.Memory} {base : Addr}
    (h : ∀ j < bodySize p, m (base + addr j) = linkedByte p j) {off : Nat} (ho : off + 2 ≤ bodySize p) :
    readValue m (base + addr off) 2 = half p off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {p : Preset} {m : Lantern.Reference.Memory} {base : Addr}
    (h : ∀ j < bodySize p, m (base + addr j) = linkedByte p j) {off : Nat} (ho : off + 4 ≤ bodySize p) :
    readValue m (base + addr off) 4 = word p off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {p : Preset} {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off : Nat} (ho : off < fetchBytes p) :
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

theorem fetchSpan {p : Preset} {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ fetchBytes p) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem retire16 {p : Preset} {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0)
    (hr : off + 2 ≤ bodySize p) (hf : off % 4 = 0 → off + 4 ≤ fetchBytes p)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half p off) = true)
    (decode : (ext_decode_compressed (half p off)).run m = .ok i m)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hbody := bodyFits p
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have hf' (ha : is_aligned_vaddr (.Virtaddr s.pc) 4 = true) : off + 4 ≤ fetchBytes p := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at ha
    have hz : s.pc.toNat % 4 = 0 := by
      change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at ha
      rw [← Int.ofNat_tmod] at ha
      exact Int.ofNat.inj ha
    rw [hpcNat] at hz
    apply hf
    omega
  exact stepScalar_rvc m m' s agree b hpc2 win2 (fun ha => hpc ▸ hpl.window.offset (hf' ha))
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun ha => hpc ▸ fetchSpan hpl (hf' ha))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire

theorem retire32 {p : Preset} {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ bodySize p)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half p off) = false) (decode : (ext_decode (word p off)).run m = .ok i m)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hfit := bodyFits p
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (by omega)
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
