import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.GetValidatorsSweepWithdrawals
import LanternModels.RISCV64.lantern_get_validators_sweep_withdrawalsImage

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

def rawImage : Mode → ByteArray
  | .legacy => lantern_get_validators_sweep_withdrawals.bytes0
  | .modern => lantern_get_validators_sweep_withdrawals.bytes1
  | .gloas => lantern_get_validators_sweep_withdrawals.bytes2
  | .legacyMin => lantern_get_validators_sweep_withdrawals.bytes3
  | .modernMin => lantern_get_validators_sweep_withdrawals.bytes4
  | .gloasMin => lantern_get_validators_sweep_withdrawals.bytes5

theorem reloc0 : lantern_get_validators_sweep_withdrawals.relocations0 = [
  ⟨0x8, ".local+0x26c", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x274", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0x27c", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x94", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xd8", "R_RISCV_BRANCH"⟩,
  ⟨0xd4, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xc0", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x118, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x128, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x160", "R_RISCV_JAL"⟩,
  ⟨0x148, ".local+0x150", "R_RISCV_BRANCH"⟩,
  ⟨0x154, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x158, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x24c, ".local+0x254", "R_RISCV_BRANCH"⟩,
  ⟨0x260, ".local+0x68", "R_RISCV_JAL"⟩
] := by decide
theorem reloc1 : lantern_get_validators_sweep_withdrawals.relocations1 = [
  ⟨0x8, ".local+0x26c", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x274", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0x27c", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x94", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xd8", "R_RISCV_BRANCH"⟩,
  ⟨0xd4, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xc0", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x118, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x128, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x160", "R_RISCV_JAL"⟩,
  ⟨0x148, ".local+0x150", "R_RISCV_BRANCH"⟩,
  ⟨0x154, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x158, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x24c, ".local+0x254", "R_RISCV_BRANCH"⟩,
  ⟨0x260, ".local+0x68", "R_RISCV_JAL"⟩
] := by decide
theorem reloc2 : lantern_get_validators_sweep_withdrawals.relocations2 = [
  ⟨0x8, ".local+0x26c", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x274", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0x27c", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x94", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xd8", "R_RISCV_BRANCH"⟩,
  ⟨0xd4, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xc0", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x118, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x128, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x160", "R_RISCV_JAL"⟩,
  ⟨0x148, ".local+0x150", "R_RISCV_BRANCH"⟩,
  ⟨0x154, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x158, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x24c, ".local+0x254", "R_RISCV_BRANCH"⟩,
  ⟨0x260, ".local+0x68", "R_RISCV_JAL"⟩
] := by decide
theorem reloc3 : lantern_get_validators_sweep_withdrawals.relocations3 = [
  ⟨0x8, ".local+0x26c", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x274", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0x27c", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x94", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xd8", "R_RISCV_BRANCH"⟩,
  ⟨0xd4, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xc0", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x118, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x128, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x160", "R_RISCV_JAL"⟩,
  ⟨0x148, ".local+0x150", "R_RISCV_BRANCH"⟩,
  ⟨0x154, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x158, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x24c, ".local+0x254", "R_RISCV_BRANCH"⟩,
  ⟨0x260, ".local+0x68", "R_RISCV_JAL"⟩
] := by decide
theorem reloc4 : lantern_get_validators_sweep_withdrawals.relocations4 = [
  ⟨0x8, ".local+0x26c", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x274", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0x27c", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x94", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xd8", "R_RISCV_BRANCH"⟩,
  ⟨0xd4, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xc0", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x118, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x128, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x160", "R_RISCV_JAL"⟩,
  ⟨0x148, ".local+0x150", "R_RISCV_BRANCH"⟩,
  ⟨0x154, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x158, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x24c, ".local+0x254", "R_RISCV_BRANCH"⟩,
  ⟨0x260, ".local+0x68", "R_RISCV_JAL"⟩
] := by decide
theorem reloc5 : lantern_get_validators_sweep_withdrawals.relocations5 = [
  ⟨0x8, ".local+0x26c", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x274", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x264", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0x27c", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x94", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xd8", "R_RISCV_BRANCH"⟩,
  ⟨0xd4, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xc0", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x118, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x128, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x160", "R_RISCV_JAL"⟩,
  ⟨0x148, ".local+0x150", "R_RISCV_BRANCH"⟩,
  ⟨0x154, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x158, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x284", "R_RISCV_BRANCH"⟩,
  ⟨0x24c, ".local+0x254", "R_RISCV_BRANCH"⟩,
  ⟨0x260, ".local+0x68", "R_RISCV_JAL"⟩
] := by decide

theorem bodySize (pr : Mode) : (rawImage pr).size = 652 := by
  cases pr <;> decide

abbrev sd (rs base : Reg) (o : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (o,.Regidx rs,.Regidx base,8))
theorem extM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl


abbrev high (d : Reg) (n : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (n,.Regidx d,.LUI))

abbrev getByte (d base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off,.Regidx base,.Regidx d,true,1))
abbrev putByte (d base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off,.Regidx d,.Regidx base,1))

def linkedByte (pr : Mode) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage pr).size then (rawImage pr)[i].toBitVec else 0
  if i = 8 then 0x63 else
  if i = 9 then 0xe2 else
  if i = 11 then 0x27 else
  if i = 20 then 0x63 else
  if i = 21 then 0xe0 else
  if i = 23 then 0x27 else
  if i = 108 then 0x63 else
  if i = 109 then 0xfc else
  if i = 111 then 0x1f else
  if i = 112 then 0x63 else
  if i = 113 then 0xfa else
  if i = 115 then 0x1e else
  if i = 124 then 0x63 else
  if i = 125 then 0xf4 else
  if i = 127 then 0x1f else
  if i = 128 then 0x63 else
  if i = 129 then 0xfe else
  if i = 131 then 0x1e else
  if i = 148 then 0x63 else
  if i = 149 then 0x2 else
  if i = 151 then 0x2 else
  if i = 156 then 0x63 else
  if i = 157 then 0x98 else
  if i = 159 then 0x1 else
  if i = 168 then 0x63 else
  if i = 169 then 0xee else
  if i = 171 then 0x1c else
  if i = 181 then 0xf0 else
  if i = 182 then 0x1f else
  if i = 183 then 0xfe else
  if i = 192 then 0x63 else
  if i = 193 then 0x2 else
  if i = 195 then 0x2 else
  if i = 200 then 0x63 else
  if i = 201 then 0x98 else
  if i = 203 then 0x1 else
  if i = 212 then 0x63 else
  if i = 213 then 0xe8 else
  if i = 215 then 0x1a else
  if i = 225 then 0xf0 else
  if i = 226 then 0x1f else
  if i = 227 then 0xfe else
  if i = 248 then 0x63 else
  if i = 249 then 0xe6 else
  if i = 251 then 0x18 else
  if i = 280 then 0x63 else
  if i = 281 then 0x86 else
  if i = 283 then 0x1 else
  if i = 288 then 0x63 else
  if i = 289 then 0x94 else
  if i = 291 then 0x13 else
  if i = 296 then 0x63 else
  if i = 297 then 0x66 else
  if i = 299 then 0x0 else
  if i = 300 then 0x63 else
  if i = 301 then 0x8e else
  if i = 303 then 0x10 else
  if i = 305 then 0x0 else
  if i = 306 then 0x0 else
  if i = 307 then 0x3 else
  if i = 328 then 0x63 else
  if i = 329 then 0x84 else
  if i = 331 then 0x0 else
  if i = 340 then 0x63 else
  if i = 341 then 0x1a else
  if i = 343 then 0xe else
  if i = 344 then 0x63 else
  if i = 345 then 0x78 else
  if i = 347 then 0xe else
  if i = 380 then 0x63 else
  if i = 381 then 0x84 else
  if i = 383 then 0x10 else
  if i = 588 then 0x63 else
  if i = 589 then 0xe4 else
  if i = 591 then 0x0 else
  if i = 609 then 0xf0 else
  if i = 610 then 0x9f else
  if i = 611 then 0xe0 else
  raw

variable {pr : Mode}
abbrev half (pr : Mode) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Mode) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Mode) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Mode) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Mode) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 652, m (b + addr j) = linkedByte pr j

structure Placed (pr : Mode) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 652
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 652 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 652) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 652) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 652) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 652) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 652)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half pr off) = false) (decode : Dec32 pr m off i)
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


end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
