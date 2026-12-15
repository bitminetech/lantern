import LanternProofs.RISCV64.lantern_app_db_record.Execution

namespace Lantern.Proofs.RISCV64.lantern_app_db_record

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem decode_00053283 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00053283#32).run m = .ok (load 5 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00853303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00853303#32).run m = .ok (load 6 8) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000f13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000f13#32).run m = .ok (addi 30 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_05028393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05028393#32).run m = .ok (addi 7 5 80) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_02736a63 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02736a63#32).run m = .ok (branch 6 7 52 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_40730333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x40730333#32).run m = .ok (alu 6 6 7 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00558533 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00558533#32).run m = .ok (alu 10 11 5 .ADD) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_04853e03 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04853e03#32).run m = .ok (load 28 72) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03c36263 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03c36263#32).run m = .ok (branch 6 28 36 .BLTU) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03853303 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03853303#32).run m = .ok (load 6 56) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_04053383 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x04053383#32).run m = .ok (load 7 64) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_41c30333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x41c30333#32).run m = .ok (alu 6 6 28 .SUB) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_fe830313 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe830313#32).run m = .ok (addi 6 6 4072) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_fe838393 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe838393#32).run m = .ok (addi 7 7 4072) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00736333 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00736333#32).run m = .ok (alu 6 6 7 .OR) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00031463 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00031463#32).run m = .ok (branch 6 0 8 .BNE) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_03828f13 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x03828f13#32).run m = .ok (addi 30 5 56) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_01e63023 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01e63023#32).run m = .ok (store 30 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00000513 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000513#32).run m = .ok (addi 10 0 0) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

private theorem decode_00008067 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00008067#32).run m = .ok (returnInst) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, run_encdec_reg_ok,
    run_andM, run_orM, run_pause_ok, run_zicfilp_off m b.bare, encdec_bop_backwards,
    run_extM_ok m b, encdec_mul_op_backwards, encdec_iop_backwards, encdec_sop_backwards, Sail.BitVec.extractLsb,
    BitVec.extractLsb, ite_false, ite_true] <;> rfl

set_option maxHeartbeats 12000000 in
theorem decodeAt (m : SailMachine) (b : ScalarBoard m) (i : Fin 20) :
    (ext_decode (word (4 * (i.val : Nat)))).run m = .ok (atIns i.val) m := by
  rw [wordEncoding]
  have hi := i.isLt
  have choices : i.val = 0 ∨
      i.val = 1 ∨
      i.val = 2 ∨
      i.val = 3 ∨
      i.val = 4 ∨
      i.val = 5 ∨
      i.val = 6 ∨
      i.val = 7 ∨
      i.val = 8 ∨
      i.val = 9 ∨
      i.val = 10 ∨
      i.val = 11 ∨
      i.val = 12 ∨
      i.val = 13 ∨
      i.val = 14 ∨
      i.val = 15 ∨
      i.val = 16 ∨
      i.val = 17 ∨
      i.val = 18 ∨
      i.val = 19 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact decode_00053283 m b
  · rw [h]; exact decode_00853303 m b
  · rw [h]; exact decode_00000f13 m b
  · rw [h]; exact decode_05028393 m b
  · rw [h]; exact decode_02736a63 m b
  · rw [h]; exact decode_40730333 m b
  · rw [h]; exact decode_00558533 m b
  · rw [h]; exact decode_04853e03 m b
  · rw [h]; exact decode_03c36263 m b
  · rw [h]; exact decode_03853303 m b
  · rw [h]; exact decode_04053383 m b
  · rw [h]; exact decode_41c30333 m b
  · rw [h]; exact decode_fe830313 m b
  · rw [h]; exact decode_fe838393 m b
  · rw [h]; exact decode_00736333 m b
  · rw [h]; exact decode_00031463 m b
  · rw [h]; exact decode_03828f13 m b
  · rw [h]; exact decode_01e63023 m b
  · rw [h]; exact decode_00000513 m b
  · rw [h]; exact decode_00008067 m b

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 80, m (base + addr i) = linkedByte i)) {off : Nat} (ho : off + 2 ≤ 80) :
    readValue m (base + addr off) 2 = half off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 80, m (base + addr i) = linkedByte i)) {off : Nat} (ho : off + 4 ≤ 80) :
    readValue m (base + addr off) 4 = word off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 80) :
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
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 80) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 80)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half off) = false) (decode : (ext_decode (word off)).run m = .ok i m)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; have hb := hpl.aligned; omega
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

end Lantern.Proofs.RISCV64.lantern_app_db_record
