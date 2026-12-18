import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternProofs.ComputeCommitteeMemory
import LanternModels.RISCV64.lantern_compute_committeeImage

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

abbrev high : instruction := .Make_instruction_U (.UTYPE (0,.Regidx 1,.AUIPC))
abbrev invoke : instruction := .Make_instruction_J (.JALR (-1160,.Regidx 1,.Regidx 1))
abbrev cpuStep := ForkDataRoot.cpuStep
abbrev event := ForkDataRoot.event
def rawImage : Preset → ByteArray
  | .mainnet => lantern_compute_committee.bytes0
  | .minimal => lantern_compute_committee.bytes0
theorem bodySize (pr : Preset) : (rawImage pr).size = 308 := by cases pr <;> decide

abbrev sd (rs base : Reg) (o : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (o,.Regidx rs,.Regidx base,8))
theorem extM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

abbrev mulhi : instruction :=
  .Make_instruction_M (.MUL (.Regidx 6,.Regidx 5,.Regidx 29,lantern_store_size.mulhuOp))
abbrev mullo : instruction :=
  .Make_instruction_M (.MUL (.Regidx 6,.Regidx 5,.Regidx 28,lantern_store_size.mulOp))
abbrev quotient (r : Reg) : instruction :=
  .Make_instruction_D (.DIV (.Regidx 7,.Regidx 28,.Regidx r,true))
def relocations : List Relocation := [
  ⟨0x4c, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x54, ".local+0x11c", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, ".local+0x11c", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x78", "R_RISCV_BRANCH"⟩,
  ⟨0x74, ".local+0x124", "R_RISCV_BRANCH"⟩,
  ⟨0x88, ".local+0x12c", "R_RISCV_BRANCH"⟩,
  ⟨0x9c, ".local+0xe4", "R_RISCV_BRANCH"⟩,
  ⟨0xb8, "lantern_compute_shuffled_index", "R_RISCV_CALL_PLT"⟩,
  ⟨0xc0, ".local+0xe8", "R_RISCV_BRANCH"⟩,
  ⟨0xe0, ".local+0x9c", "R_RISCV_JAL"⟩,
  ⟨0x120, ".local+0xe8", "R_RISCV_JAL"⟩,
  ⟨0x128, ".local+0xe8", "R_RISCV_JAL"⟩,
  ⟨0x130, ".local+0xe8", "R_RISCV_JAL"⟩
]
theorem relocationTargets : lantern_compute_committee.relocations0 = relocations := by decide

/-- Apply the local branches, direct call and jumps. -/
def linkedByte (pr : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage pr).size then (rawImage pr)[i].toBitVec else 0
  if i = 77 then 0x8c else
  if i = 79 then 0xc else
  if i = 85 then 0x4 else
  if i = 87 then 0xc else
  if i = 95 then 0xc else
  if i = 113 then 0x84 else
  if i = 117 then 0xe8 else
  if i = 119 then 0xb else
  if i = 137 then 0x62 else
  if i = 139 then 0xb else
  if i = 157 then 0xf4 else
  if i = 159 then 0x5 else
  if i = 190 then 0x80 else
  if i = 191 then 0xb7 else
  if i = 193 then 0x14 else
  if i = 195 then 0x2 else
  if i = 225 then 0xf0 else
  if i = 226 then 0xdf else
  if i = 227 then 0xfb else
  if i = 289 then 0xf0 else
  if i = 290 then 0x9f else
  if i = 291 then 0xfc else
  if i = 297 then 0xf0 else
  if i = 298 then 0x1f else
  if i = 299 then 0xfc else
  if i = 305 then 0xf0 else
  if i = 306 then 0x9f else
  if i = 307 then 0xfb else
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

end Lantern.Proofs.RISCV64.ComputeCommittee
