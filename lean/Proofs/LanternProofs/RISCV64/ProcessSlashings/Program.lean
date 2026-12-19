import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.ProcessSlashings
import LanternModels.RISCV64.lantern_process_slashingsImage

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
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
  | .phase0 => lantern_process_slashings.bytes0
  | .altair => lantern_process_slashings.bytes1
  | .bellatrix => lantern_process_slashings.bytes2
  | .electra => lantern_process_slashings.bytes3
  | .smallAltair => lantern_process_slashings.bytes4
  | .smallBellatrix => lantern_process_slashings.bytes5
  | .smallElectra => lantern_process_slashings.bytes6

theorem reloc0 : lantern_process_slashings.relocations0 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide
theorem reloc1 : lantern_process_slashings.relocations1 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide
theorem reloc2 : lantern_process_slashings.relocations2 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide
theorem reloc3 : lantern_process_slashings.relocations3 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide
theorem reloc4 : lantern_process_slashings.relocations4 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide
theorem reloc5 : lantern_process_slashings.relocations5 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide
theorem reloc6 : lantern_process_slashings.relocations6 = [
  ⟨0x1c, ".local+0x188", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x3c, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x58", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x34", "R_RISCV_JAL"⟩,
  ⟨0x6c, ".local+0x74", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xa4, ".local+0x8c", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x114, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x11c, ".local+0x15c", "R_RISCV_BRANCH"⟩,
  ⟨0x12c, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x148", "R_RISCV_BRANCH"⟩,
  ⟨0x140, ".local+0x178", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x154", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x108", "R_RISCV_JAL"⟩
] := by decide

theorem bodySize (pr : Mode) : (rawImage pr).size = 400 := by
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
  if i = 28 then 0x63 else
  if i = 29 then 0xe6 else
  if i = 31 then 0x16 else
  if i = 52 then 0x63 else
  if i = 53 then 0x8 else
  if i = 55 then 0x2 else
  if i = 60 then 0x63 else
  if i = 61 then 0x6e else
  if i = 63 then 0x0 else
  if i = 68 then 0x63 else
  if i = 69 then 0x7a else
  if i = 71 then 0x0 else
  if i = 80 then 0x63 else
  if i = 81 then 0x64 else
  if i = 83 then 0x13 else
  if i = 97 then 0xf0 else
  if i = 98 then 0x5f else
  if i = 99 then 0xfd else
  if i = 108 then 0x63 else
  if i = 109 then 0xf4 else
  if i = 111 then 0x0 else
  if i = 148 then 0x63 else
  if i = 149 then 0x62 else
  if i = 151 then 0xe else
  if i = 164 then 0xe3 else
  if i = 165 then 0x14 else
  if i = 167 then 0xfe else
  if i = 176 then 0x63 else
  if i = 177 then 0x14 else
  if i = 179 then 0xc else
  if i = 184 then 0x63 else
  if i = 185 then 0xe4 else
  if i = 187 then 0x1 else
  if i = 208 then 0x63 else
  if i = 209 then 0x8 else
  if i = 211 then 0x0 else
  if i = 264 then 0x63 else
  if i = 265 then 0x2 else
  if i = 267 then 0x6 else
  if i = 276 then 0x63 else
  if i = 277 then 0x84 else
  if i = 279 then 0x4 else
  if i = 284 then 0x63 else
  if i = 285 then 0x90 else
  if i = 287 then 0x4 else
  if i = 300 then 0x63 else
  if i = 301 then 0x16 else
  if i = 303 then 0x4 else
  if i = 308 then 0x63 else
  if i = 309 then 0x8a else
  if i = 311 then 0x0 else
  if i = 320 then 0x63 else
  if i = 321 then 0x1c else
  if i = 323 then 0x2 else
  if i = 332 then 0x63 else
  if i = 333 then 0x74 else
  if i = 335 then 0x0 else
  if i = 361 then 0xf0 else
  if i = 362 then 0x1f else
  if i = 363 then 0xfa else
  raw

variable {pr : Mode}
abbrev half (pr : Mode) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Mode) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Mode) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Mode) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Mode) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 400, m (b + addr j) = linkedByte pr j

structure Placed (pr : Mode) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 400
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 400 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 400) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 400) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 400) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 400) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 400)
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


end Lantern.Proofs.RISCV64.ProcessSlashings
