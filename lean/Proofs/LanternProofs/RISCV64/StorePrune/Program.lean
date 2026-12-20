import LanternReference.GetIndexForNewBuilder
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternReference.StorePrune
import LanternModels.RISCV64.lantern_store_pruneImage

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StorePrune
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
  | .mainnet => lantern_store_prune.bytes0
  | .minimal => lantern_store_prune.bytes1

theorem reloc0 : lantern_store_prune.relocations0 = [
  ⟨0x2e, ".local+0x1a8", "R_RISCV_BRANCH"⟩,
  ⟨0x5e, ".local+0x18a", "R_RISCV_BRANCH"⟩,
  ⟨0x6e, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x76, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x7e, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x86, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x8e, ".local+0xd2", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0xbc, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0x8e", "R_RISCV_RVC_JUMP"⟩,
  ⟨0xd4, ".local+0x140", "R_RISCV_BRANCH"⟩,
  ⟨0xe4, ".local+0x13c", "R_RISCV_BRANCH"⟩,
  ⟨0xf6, ".local+0x106", "R_RISCV_BRANCH"⟩,
  ⟨0x10c, ".local+0x116", "R_RISCV_BRANCH"⟩,
  ⟨0x116, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x13e, ".local+0xd4", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x14a, ".local+0x16a", "R_RISCV_BRANCH"⟩,
  ⟨0x152, ".local+0x162", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x14a", "R_RISCV_RVC_JUMP"⟩
] := by decide

theorem reloc1 : lantern_store_prune.relocations1 = [
  ⟨0x2e, ".local+0x1a8", "R_RISCV_BRANCH"⟩,
  ⟨0x5e, ".local+0x18a", "R_RISCV_BRANCH"⟩,
  ⟨0x6e, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x76, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x7e, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x86, ".local+0x5e", "R_RISCV_BRANCH"⟩,
  ⟨0x8e, ".local+0xd2", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0xbc, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0x8e", "R_RISCV_RVC_JUMP"⟩,
  ⟨0xd4, ".local+0x140", "R_RISCV_BRANCH"⟩,
  ⟨0xe4, ".local+0x13c", "R_RISCV_BRANCH"⟩,
  ⟨0xf6, ".local+0x106", "R_RISCV_BRANCH"⟩,
  ⟨0x10c, ".local+0x116", "R_RISCV_BRANCH"⟩,
  ⟨0x116, ".local+0x134", "R_RISCV_BRANCH"⟩,
  ⟨0x13e, ".local+0xd4", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x14a, ".local+0x16a", "R_RISCV_BRANCH"⟩,
  ⟨0x152, ".local+0x162", "R_RISCV_BRANCH"⟩,
  ⟨0x168, ".local+0x14a", "R_RISCV_RVC_JUMP"⟩
] := by decide

theorem bodySize (pr : Preset) : (rawImage pr).size = 452 := by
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
  if i = 47 then 0xed else
  if i = 49 then 0x16 else
  if i = 95 then 0x6 else
  if i = 97 then 0x12 else
  if i = 110 then 0xe3 else
  if i = 111 then 0x18 else
  if i = 113 then 0xfe else
  if i = 118 then 0xe3 else
  if i = 119 then 0x14 else
  if i = 121 then 0xfe else
  if i = 126 then 0xe3 else
  if i = 129 then 0xfe else
  if i = 134 then 0xe3 else
  if i = 135 then 0x1c else
  if i = 137 then 0xfc else
  if i = 143 then 0x72 else
  if i = 145 then 0x5 else
  if i = 149 then 0x68 else
  if i = 151 then 0x3 else
  if i = 153 then 0x4 else
  if i = 155 then 0x3 else
  if i = 169 then 0x8e else
  if i = 173 then 0xec else
  if i = 189 then 0x4 else
  if i = 208 then 0x7d else
  if i = 209 then 0xbf else
  if i = 213 then 0x76 else
  if i = 215 then 0x7 else
  if i = 229 then 0x8c else
  if i = 231 then 0x4 else
  if i = 247 then 0x8 else
  if i = 269 then 0x5 else
  if i = 279 then 0xf else
  if i = 318 then 0x59 else
  if i = 319 then 0xbf else
  if i = 333 then 0x2 else
  if i = 339 then 0xf8 else
  if i = 360 then 0xcd else
  if i = 361 then 0xb7 else
  raw

variable {pr : Preset}
abbrev half (pr : Preset) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Preset) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 452, m (b + addr j) = linkedByte pr j

structure Placed (pr : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 452
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 452 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 452) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 452) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 452) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 452) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 452)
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


end Lantern.Proofs.RISCV64.StorePrune
