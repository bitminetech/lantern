import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.WeighJustificationAndFinalization
import LanternModels.RISCV64.lantern_weigh_justification_and_finalizationImage

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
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
  | .mainnet => lantern_weigh_justification_and_finalization.bytes0
  | .minimal => lantern_weigh_justification_and_finalization.bytes1

theorem reloc0 : lantern_weigh_justification_and_finalization.relocations0 = [
  ⟨0x10, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x1c, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x2c, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x54, ".local+0x90", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x84, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xa0, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc4, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0xd8, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xf4, ".local+0x114", "R_RISCV_BRANCH"⟩,
  ⟨0x104, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x114", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x140", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x140", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x15c, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x160, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x178, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x188, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x18c, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x198, ".local+0x1c4", "R_RISCV_BRANCH"⟩,
  ⟨0x1f0, ".local+0x238", "R_RISCV_BRANCH"⟩
] := by decide
theorem reloc1 : lantern_weigh_justification_and_finalization.relocations1 = [
  ⟨0x10, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x1c, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x2c, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x54, ".local+0x90", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0x84, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xa0, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xc4, ".local+0x248", "R_RISCV_BRANCH"⟩,
  ⟨0xd8, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0xf4, ".local+0x114", "R_RISCV_BRANCH"⟩,
  ⟨0x104, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x108, ".local+0x114", "R_RISCV_BRANCH"⟩,
  ⟨0x120, ".local+0x140", "R_RISCV_BRANCH"⟩,
  ⟨0x130, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x140", "R_RISCV_BRANCH"⟩,
  ⟨0x14c, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x15c, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x160, ".local+0x16c", "R_RISCV_BRANCH"⟩,
  ⟨0x178, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x188, ".local+0x258", "R_RISCV_BRANCH"⟩,
  ⟨0x18c, ".local+0x198", "R_RISCV_BRANCH"⟩,
  ⟨0x198, ".local+0x1c4", "R_RISCV_BRANCH"⟩,
  ⟨0x1f0, ".local+0x238", "R_RISCV_BRANCH"⟩
] := by decide

theorem bodySize (pr : Preset) : (rawImage pr).size = 616 := by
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
  if i = 16 then 0x63 else
  if i = 17 then 0xe4 else
  if i = 19 then 0x24 else
  if i = 28 then 0x63 else
  if i = 29 then 0xee else
  if i = 31 then 0x22 else
  if i = 44 then 0x63 else
  if i = 45 then 0xe6 else
  if i = 47 then 0x22 else
  if i = 84 then 0x63 else
  if i = 85 then 0xee else
  if i = 87 then 0x2 else
  if i = 92 then 0x63 else
  if i = 93 then 0x4 else
  if i = 95 then 0x0 else
  if i = 112 then 0x63 else
  if i = 113 then 0xfc else
  if i = 115 then 0x1d else
  if i = 132 then 0x63 else
  if i = 133 then 0xea else
  if i = 135 then 0x1c else
  if i = 160 then 0x63 else
  if i = 161 then 0xec else
  if i = 163 then 0x1a else
  if i = 172 then 0x63 else
  if i = 173 then 0xe6 else
  if i = 175 then 0x1a else
  if i = 176 then 0x63 else
  if i = 177 then 0xea else
  if i = 179 then 0x2 else
  if i = 196 then 0x63 else
  if i = 197 then 0xf2 else
  if i = 199 then 0x19 else
  if i = 216 then 0x63 else
  if i = 217 then 0xe0 else
  if i = 219 then 0x18 else
  if i = 244 then 0x63 else
  if i = 245 then 0x90 else
  if i = 247 then 0x2 else
  if i = 260 then 0x63 else
  if i = 261 then 0xea else
  if i = 263 then 0x14 else
  if i = 264 then 0x63 else
  if i = 265 then 0x96 else
  if i = 267 then 0x0 else
  if i = 288 then 0x63 else
  if i = 289 then 0x90 else
  if i = 291 then 0x2 else
  if i = 304 then 0x63 else
  if i = 305 then 0xe4 else
  if i = 307 then 0x12 else
  if i = 308 then 0x63 else
  if i = 309 then 0x96 else
  if i = 311 then 0x0 else
  if i = 332 then 0x63 else
  if i = 333 then 0x90 else
  if i = 335 then 0x2 else
  if i = 348 then 0x63 else
  if i = 349 then 0xee else
  if i = 351 then 0xe else
  if i = 352 then 0x63 else
  if i = 353 then 0x96 else
  if i = 355 then 0x0 else
  if i = 376 then 0x63 else
  if i = 377 then 0x90 else
  if i = 379 then 0x2 else
  if i = 392 then 0x63 else
  if i = 393 then 0xe8 else
  if i = 395 then 0xc else
  if i = 396 then 0x63 else
  if i = 397 then 0x96 else
  if i = 399 then 0x0 else
  if i = 408 then 0x63 else
  if i = 409 then 0x86 else
  if i = 411 then 0x2 else
  if i = 496 then 0x63 else
  if i = 497 then 0x4 else
  if i = 499 then 0x4 else
  raw

variable {pr : Preset}
abbrev half (pr : Preset) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Preset) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 616, m (b + addr j) = linkedByte pr j

structure Placed (pr : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 616
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 616 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 616) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 616) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 616) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 616) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 616)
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


end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
