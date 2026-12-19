import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.GetBuildersSweepWithdrawals
import LanternModels.RISCV64.lantern_get_builders_sweep_withdrawalsImage

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

def rawImage : Preset → ByteArray
  | .mainnet => lantern_get_builders_sweep_withdrawals.bytes0
  | .minimal => lantern_get_builders_sweep_withdrawals.bytes1

theorem reloc0 : lantern_get_builders_sweep_withdrawals.relocations0 = [
  ⟨0x8, ".local+0x214", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x21c", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x20c", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x20c", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x20c", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x224", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0xb0", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xa4", "R_RISCV_BRANCH"⟩,
  ⟨0xa0, ".local+0x22c", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0x8c", "R_RISCV_JAL"⟩,
  ⟨0xb8, ".local+0xdc", "R_RISCV_BRANCH"⟩,
  ⟨0xc0, ".local+0xd0", "R_RISCV_BRANCH"⟩,
  ⟨0xcc, ".local+0x22c", "R_RISCV_BRANCH"⟩,
  ⟨0xd8, ".local+0xb8", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x1f0", "R_RISCV_BRANCH"⟩,
  ⟨0x100, ".local+0x1f0", "R_RISCV_BRANCH"⟩,
  ⟨0x124, ".local+0x22c", "R_RISCV_BRANCH"⟩,
  ⟨0x1f4, ".local+0x1fc", "R_RISCV_BRANCH"⟩,
  ⟨0x208, ".local+0x58", "R_RISCV_JAL"⟩
] := by decide
theorem reloc1 : lantern_get_builders_sweep_withdrawals.relocations1 = [
  ⟨0x8, ".local+0x214", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x21c", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x20c", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x20c", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x20c", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x224", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0xb0", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xa4", "R_RISCV_BRANCH"⟩,
  ⟨0xa0, ".local+0x22c", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0x8c", "R_RISCV_JAL"⟩,
  ⟨0xb8, ".local+0xdc", "R_RISCV_BRANCH"⟩,
  ⟨0xc0, ".local+0xd0", "R_RISCV_BRANCH"⟩,
  ⟨0xcc, ".local+0x22c", "R_RISCV_BRANCH"⟩,
  ⟨0xd8, ".local+0xb8", "R_RISCV_JAL"⟩,
  ⟨0xf8, ".local+0x1f0", "R_RISCV_BRANCH"⟩,
  ⟨0x100, ".local+0x1f0", "R_RISCV_BRANCH"⟩,
  ⟨0x124, ".local+0x22c", "R_RISCV_BRANCH"⟩,
  ⟨0x1f4, ".local+0x1fc", "R_RISCV_BRANCH"⟩,
  ⟨0x208, ".local+0x58", "R_RISCV_JAL"⟩
] := by decide

theorem bodySize (pr : Preset) : (rawImage pr).size = 564 := by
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

def linkedByte (pr : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage pr).size then (rawImage pr)[i].toBitVec else 0
  if i = 8 then 0x63 else
  if i = 9 then 0xe6 else
  if i = 11 then 0x21 else
  if i = 20 then 0x63 else
  if i = 21 then 0xe4 else
  if i = 23 then 0x21 else
  if i = 92 then 0x63 else
  if i = 93 then 0xf8 else
  if i = 95 then 0x1b else
  if i = 96 then 0x63 else
  if i = 97 then 0xf6 else
  if i = 99 then 0x1a else
  if i = 108 then 0x63 else
  if i = 109 then 0xf0 else
  if i = 111 then 0x1b else
  if i = 112 then 0x63 else
  if i = 113 then 0xfa else
  if i = 115 then 0x1a else
  if i = 140 then 0x63 else
  if i = 141 then 0x2 else
  if i = 143 then 0x2 else
  if i = 148 then 0x63 else
  if i = 149 then 0x98 else
  if i = 151 then 0x1 else
  if i = 160 then 0x63 else
  if i = 161 then 0xe6 else
  if i = 163 then 0x18 else
  if i = 173 then 0xf0 else
  if i = 174 then 0x1f else
  if i = 175 then 0xfe else
  if i = 184 then 0x63 else
  if i = 185 then 0x2 else
  if i = 187 then 0x2 else
  if i = 192 then 0x63 else
  if i = 193 then 0x98 else
  if i = 195 then 0x1 else
  if i = 204 then 0x63 else
  if i = 205 then 0xe0 else
  if i = 207 then 0x16 else
  if i = 217 then 0xf0 else
  if i = 218 then 0x1f else
  if i = 219 then 0xfe else
  if i = 248 then 0x63 else
  if i = 249 then 0x6c else
  if i = 251 then 0xe else
  if i = 256 then 0x63 else
  if i = 257 then 0xf8 else
  if i = 259 then 0xe else
  if i = 292 then 0x63 else
  if i = 293 then 0x84 else
  if i = 295 then 0x10 else
  if i = 500 then 0x63 else
  if i = 501 then 0xe4 else
  if i = 503 then 0x0 else
  if i = 521 then 0xf0 else
  if i = 522 then 0x1f else
  if i = 523 then 0xe5 else
  raw

variable {pr : Preset}
abbrev half (pr : Preset) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Preset) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 564, m (b + addr j) = linkedByte pr j

structure Placed (pr : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 564
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 564 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 564) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 564) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 564) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 564) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 564)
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


end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
