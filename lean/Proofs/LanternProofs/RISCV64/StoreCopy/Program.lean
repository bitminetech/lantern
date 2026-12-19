import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.StoreCopy
import LanternModels.RISCV64.lantern_store_copyImage

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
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
  | .mainnet => lantern_store_copy.bytes0
  | .minimal => lantern_store_copy.bytes1

theorem reloc0 : lantern_store_copy.relocations0 = [
  ⟨0xc, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x20, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x30, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x90", "R_RISCV_BRANCH"⟩,
  ⟨0x90, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0x104", "R_RISCV_BRANCH"⟩,
  ⟨0x104, ".local+0x120", "R_RISCV_BRANCH"⟩,
  ⟨0x138, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x16c, ".local+0x190", "R_RISCV_BRANCH"⟩
] := by decide
theorem reloc1 : lantern_store_copy.relocations1 = [
  ⟨0xc, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x14, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x20, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x30, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x90", "R_RISCV_BRANCH"⟩,
  ⟨0x90, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0x104", "R_RISCV_BRANCH"⟩,
  ⟨0x104, ".local+0x120", "R_RISCV_BRANCH"⟩,
  ⟨0x138, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x16c, ".local+0x190", "R_RISCV_BRANCH"⟩
] := by decide

theorem bodySize (pr : Preset) : (rawImage pr).size = 416 := by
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
  if i = 12 then 0x63 else
  if i = 13 then 0x66 else
  if i = 15 then 0x19 else
  if i = 20 then 0x63 else
  if i = 21 then 0xe2 else
  if i = 23 then 0x19 else
  if i = 32 then 0x63 else
  if i = 33 then 0x9c else
  if i = 35 then 0x16 else
  if i = 48 then 0x63 else
  if i = 49 then 0x64 else
  if i = 51 then 0x16 else
  if i = 56 then 0x63 else
  if i = 57 then 0xe0 else
  if i = 59 then 0x17 else
  if i = 68 then 0x63 else
  if i = 69 then 0xea else
  if i = 71 then 0x14 else
  if i = 92 then 0x63 else
  if i = 93 then 0xea else
  if i = 95 then 0x3 else
  if i = 140 then 0xe3 else
  if i = 141 then 0xfa else
  if i = 143 then 0xfd else
  if i = 144 then 0x63 else
  if i = 145 then 0x8e else
  if i = 147 then 0x0 else
  if i = 168 then 0xe3 else
  if i = 169 then 0x96 else
  if i = 171 then 0xfe else
  if i = 208 then 0x63 else
  if i = 209 then 0xea else
  if i = 211 then 0x3 else
  if i = 256 then 0xe3 else
  if i = 257 then 0xfa else
  if i = 259 then 0xfd else
  if i = 260 then 0x63 else
  if i = 261 then 0x8e else
  if i = 263 then 0x0 else
  if i = 284 then 0xe3 else
  if i = 285 then 0x96 else
  if i = 287 then 0xfe else
  if i = 312 then 0x63 else
  if i = 313 then 0xea else
  if i = 315 then 0x3 else
  if i = 360 then 0xe3 else
  if i = 361 then 0xfa else
  if i = 363 then 0xfd else
  if i = 364 then 0x63 else
  if i = 365 then 0x82 else
  if i = 367 then 0x2 else
  if i = 396 then 0xe3 else
  if i = 397 then 0x94 else
  if i = 399 then 0xfe else
  raw

variable {pr : Preset}
abbrev half (pr : Preset) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Preset) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 416, m (b + addr j) = linkedByte pr j

structure Placed (pr : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 416
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 416 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 416) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 416) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 416) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 416) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 416)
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


end Lantern.Proofs.RISCV64.StoreCopy
