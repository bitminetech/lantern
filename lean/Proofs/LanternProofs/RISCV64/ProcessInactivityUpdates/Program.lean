import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.ProcessInactivityUpdates
import LanternModels.RISCV64.lantern_process_inactivity_updatesImage

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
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
  | .mainnet => lantern_process_inactivity_updates.bytes0
  | .minimal => lantern_process_inactivity_updates.bytes1

theorem reloc0 : lantern_process_inactivity_updates.relocations0 = [
  ⟨0x2c, ".local+0x11c", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0x110", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x5c", "R_RISCV_BRANCH"⟩,
  ⟨0x58, ".local+0x6c", "R_RISCV_JAL"⟩,
  ⟨0x64, ".local+0x6c", "R_RISCV_BRANCH"⟩,
  ⟨0x84, ".local+0x110", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0xbc", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xbc", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xcc", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xcc", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xe4", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xfc", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xfc", "R_RISCV_BRANCH"⟩,
  ⟨0xcc, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0xdc, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xe8", "R_RISCV_JAL"⟩,
  ⟨0xe4, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0xe8, ".local+0xf4", "R_RISCV_BRANCH"⟩,
  ⟨0xf0, ".local+0xf8", "R_RISCV_JAL"⟩,
  ⟨0x10c, ".local+0x84", "R_RISCV_JAL"⟩
] := by decide
theorem reloc1 : lantern_process_inactivity_updates.relocations1 = [
  ⟨0x2c, ".local+0x11c", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0x110", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x5c", "R_RISCV_BRANCH"⟩,
  ⟨0x58, ".local+0x6c", "R_RISCV_JAL"⟩,
  ⟨0x64, ".local+0x6c", "R_RISCV_BRANCH"⟩,
  ⟨0x84, ".local+0x110", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0xbc", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xbc", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xcc", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xcc", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, ".local+0xe4", "R_RISCV_JAL"⟩,
  ⟨0xc0, ".local+0xfc", "R_RISCV_BRANCH"⟩,
  ⟨0xc8, ".local+0xfc", "R_RISCV_BRANCH"⟩,
  ⟨0xcc, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0xdc, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0xe8", "R_RISCV_JAL"⟩,
  ⟨0xe4, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0xe8, ".local+0xf4", "R_RISCV_BRANCH"⟩,
  ⟨0xf0, ".local+0xf8", "R_RISCV_JAL"⟩,
  ⟨0x10c, ".local+0x84", "R_RISCV_JAL"⟩
] := by decide

theorem bodySize (pr : Preset) : (rawImage pr).size = 308 := by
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
  if i = 44 then 0x63 else
  if i = 45 then 0x68 else
  if i = 47 then 0xe else
  if i = 56 then 0x63 else
  if i = 57 then 0xc else
  if i = 59 then 0xc else
  if i = 80 then 0x63 else
  if i = 81 then 0xe6 else
  if i = 83 then 0x0 else
  if i = 89 then 0x0 else
  if i = 90 then 0x40 else
  if i = 91 then 0x1 else
  if i = 100 then 0x63 else
  if i = 101 then 0xe4 else
  if i = 103 then 0x0 else
  if i = 132 then 0x63 else
  if i = 133 then 0x86 else
  if i = 135 then 0x8 else
  if i = 140 then 0x63 else
  if i = 141 then 0xf8 else
  if i = 143 then 0x2 else
  if i = 148 then 0x63 else
  if i = 149 then 0xe4 else
  if i = 151 then 0x2 else
  if i = 156 then 0x63 else
  if i = 157 then 0x98 else
  if i = 159 then 0x2 else
  if i = 168 then 0x63 else
  if i = 169 then 0x82 else
  if i = 171 then 0x2 else
  if i = 176 then 0x63 else
  if i = 177 then 0x8a else
  if i = 179 then 0x2 else
  if i = 185 then 0x0 else
  if i = 186 then 0xc0 else
  if i = 187 then 0x2 else
  if i = 192 then 0x63 else
  if i = 193 then 0x8e else
  if i = 195 then 0x2 else
  if i = 200 then 0x63 else
  if i = 201 then 0x7a else
  if i = 203 then 0x2 else
  if i = 204 then 0x63 else
  if i = 205 then 0x8c else
  if i = 207 then 0x4 else
  if i = 220 then 0x63 else
  if i = 221 then 0xe4 else
  if i = 223 then 0x4 else
  if i = 225 then 0x0 else
  if i = 226 then 0x80 else
  if i = 227 then 0x0 else
  if i = 228 then 0x63 else
  if i = 229 then 0x80 else
  if i = 231 then 0x4 else
  if i = 232 then 0x63 else
  if i = 233 then 0xf6 else
  if i = 235 then 0x0 else
  if i = 241 then 0x0 else
  if i = 242 then 0x80 else
  if i = 243 then 0x0 else
  if i = 269 then 0xf0 else
  if i = 270 then 0x9f else
  if i = 271 then 0xf7 else
  raw

variable {pr : Preset}
abbrev half (pr : Preset) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Preset) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 308, m (b + addr j) = linkedByte pr j

structure Placed (pr : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 308
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 308 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 308) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 308) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 308) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 308) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 308)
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


end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
