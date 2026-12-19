import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.GetIndexedPayloadAttestation
import LanternModels.RISCV64.lantern_get_indexed_payload_attestationImage

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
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
  | .mainnet => lantern_get_indexed_payload_attestation.bytes0
  | .minimal => lantern_get_indexed_payload_attestation.bytes1

theorem reloc0 : lantern_get_indexed_payload_attestation.relocations0 = [
  ⟨0xc, ".local+0xec", "R_RISCV_BRANCH"⟩,
  ⟨0x24, ".local+0xf4", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0xf4", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x80", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0x6c", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0xe8, "lantern_sort_u64", "R_RISCV_JAL"⟩
] := by decide
theorem reloc1 : lantern_get_indexed_payload_attestation.relocations1 = [
  ⟨0xc, ".local+0xec", "R_RISCV_BRANCH"⟩,
  ⟨0x24, ".local+0xf4", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0xf4", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x80", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0x6c", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0x64", "R_RISCV_BRANCH"⟩,
  ⟨0xe8, "lantern_sort_u64", "R_RISCV_JAL"⟩
] := by decide

theorem bodySize (pr : Preset) : (rawImage pr).size = 252 := by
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
  if i = 13 then 0x60 else
  if i = 15 then 0xe else
  if i = 36 then 0x63 else
  if i = 37 then 0xe8 else
  if i = 39 then 0xd else
  if i = 52 then 0x63 else
  if i = 53 then 0xf0 else
  if i = 55 then 0xc else
  if i = 112 then 0x63 else
  if i = 113 then 0x88 else
  if i = 115 then 0x0 else
  if i = 140 then 0xe3 else
  if i = 141 then 0x90 else
  if i = 143 then 0xfe else
  if i = 152 then 0xe3 else
  if i = 153 then 0x16 else
  if i = 155 then 0xfc else
  if i = 224 then 0xe3 else
  if i = 225 then 0x1e else
  if i = 227 then 0xfc else
  if i = 233 then 0xd0 else
  if i = 234 then 0x8f else
  if i = 235 then (if pr = .mainnet then 0xe0 else 0xe4) else
  raw

variable {pr : Preset}
abbrev half (pr : Preset) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Preset) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 252, m (b + addr j) = linkedByte pr j

structure Placed (pr : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 252
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 252 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 252) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 252) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 252) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 252) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 252)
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


end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
