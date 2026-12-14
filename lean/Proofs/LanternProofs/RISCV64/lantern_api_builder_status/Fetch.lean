import LanternProofs.RISCV64.lantern_api_builder_status.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_api_builder_status
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 2 ≤ 48) :
    readValue m (base + addr off) 2 = halfAt linkedByte off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 4 ≤ 48) :
    readValue m (base + addr off) 4 = Lantern.Proofs.RISCV64.Helpers.wordAt linkedByte off := by
  simp only [readValue_four, read32Mem, Lantern.Proofs.RISCV64.Helpers.wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 48) :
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
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 48) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)


theorem stepAt {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (placed : Placed canRead base s.mem) (i : Fin 12)
    (pc : s.pc = base + addr (4 * i.val))
    (retire : (retireScalar 4 instrs[i.val]!).run m = .ok true m') :
    stepScalar.run m = .ok (some instrs[i.val]!) m' := by
  have range : 4 * i.val + 4 ≤ 48 := by have := i.isLt; omega
  have hpcNat : s.pc.toNat = base.toNat + 4 * i.val := pc ▸ pcNat placed (by omega)
  have even : s.pc.toNat % 2 = 0 := by
    have al := placed.aligned
    rw [hpcNat]
    omega
  have hiAddr : s.pc + 2#64 = base + addr (4 * i.val + 2) := by
    rw [pc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
  have hasWord : readValue s.mem s.pc 4 = words[i.val]! := by
    rw [pc, loaded_read4 placed.loaded range, wordEncoding i]
  have wide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [pc, loaded_read2 placed.loaded (by omega), notCompressed i]
  exact stepScalar_base m m' s agree board even (pc ▸ placed.window.offset range)
    (fun _ => pc ▸ fetchSpan placed range)
    (fun _ => pc ▸ fetchSpan placed (by omega))
    (fun _ => hiAddr ▸ fetchSpan placed (by omega))
    _ hasWord wide _ (decodeWords i m board) retire

end Lantern.Proofs.RISCV64.lantern_api_builder_status
