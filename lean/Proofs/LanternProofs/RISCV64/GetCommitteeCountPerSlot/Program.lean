import LanternProofs.RISCV64.lantern_get_seed.Linked
import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternModels.RISCV64.lantern_get_committee_count_per_slotImage

noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

theorem reloc0 : lantern_get_committee_count_per_slot.relocations0 = [
  ⟨0x44, ".local+0x1c6", "R_RISCV_BRANCH"⟩,
  ⟨0x48, ".local+0x144", "R_RISCV_BRANCH"⟩,
  ⟨0x5e, "lantern_get_seed", "R_RISCV_CALL_PLT"⟩,
  ⟨0x66, ".local+0x144", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x6e, "lantern_committee_key", "R_RISCV_CALL_PLT"⟩,
  ⟨0x76, ".local+0x144", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x10e, "lantern_committee_find", "R_RISCV_CALL_PLT"⟩,
  ⟨0x13c, ".local+0x144", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x142, ".local+0x192", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x156, ".local+0x1a6", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x18a", "R_RISCV_BRANCH"⟩,
  ⟨0x180, ".local+0x18a", "R_RISCV_BRANCH"⟩,
  ⟨0x186, ".local+0x192", "R_RISCV_BRANCH"⟩,
  ⟨0x190, ".local+0x174", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x19a, ".local+0x1a0", "R_RISCV_BRANCH"⟩,
  ⟨0x1a0, ".local+0x1a6", "R_RISCV_BRANCH"⟩
] := by decide

theorem reloc1 : lantern_get_committee_count_per_slot.relocations1 = [
  ⟨0x42, ".local+0x1c0", "R_RISCV_BRANCH"⟩,
  ⟨0x46, ".local+0x142", "R_RISCV_BRANCH"⟩,
  ⟨0x5c, "lantern_get_seed", "R_RISCV_CALL_PLT"⟩,
  ⟨0x64, ".local+0x142", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x6c, "lantern_committee_key", "R_RISCV_CALL_PLT"⟩,
  ⟨0x74, ".local+0x142", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x10c, "lantern_committee_find", "R_RISCV_CALL_PLT"⟩,
  ⟨0x13a, ".local+0x142", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x140, ".local+0x18e", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x154, ".local+0x1a0", "R_RISCV_BRANCH"⟩,
  ⟨0x178, ".local+0x186", "R_RISCV_BRANCH"⟩,
  ⟨0x17c, ".local+0x186", "R_RISCV_BRANCH"⟩,
  ⟨0x182, ".local+0x18e", "R_RISCV_BRANCH"⟩,
  ⟨0x18c, ".local+0x170", "R_RISCV_RVC_BRANCH"⟩,
  ⟨0x194, ".local+0x19a", "R_RISCV_BRANCH"⟩,
  ⟨0x19a, ".local+0x1a0", "R_RISCV_BRANCH"⟩
] := by decide

structure Calls where
  seed : BitVec 64
  key : BitVec 64
  find : BitVec 64

def length (pr : Preset) : Nat := (if pr = .mainnet then 482 else 476)

def seedSite (pr : Preset) : Nat := (if pr = .mainnet then 94 else 92)
def keySite (pr : Preset) : Nat := (if pr = .mainnet then 110 else 108)
def findSite (pr : Preset) : Nat := (if pr = .mainnet then 270 else 268)


def rawImage : Preset → ByteArray
  | .mainnet => lantern_get_committee_count_per_slot.bytes0
  | .minimal => lantern_get_committee_count_per_slot.bytes1

theorem bodySize (pr : Preset) : (rawImage pr).size = length pr := by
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

def branches0 (i : Nat) (raw : BitVec 8) : BitVec 8 :=
  if i = 69 then 0x61 else
  if i = 71 then 0x18 else
  if i = 73 then 0xe else
  if i = 75 then 0xe else
  if i = 102 then 0x79 else
  if i = 103 then 0xed else
  if i = 118 then 0x79 else
  if i = 119 then 0xe5 else
  if i = 317 then 0xc5 else
  if i = 322 then 0x81 else
  if i = 323 then 0xa8 else
  if i = 343 then 0xe8 else
  if i = 345 then 0x4 else
  if i = 381 then 0xe7 else
  if i = 385 then 0xf5 else
  if i = 391 then 0xf6 else
  if i = 400 then 0xf5 else
  if i = 401 then 0xf3 else
  if i = 411 then 0xe3 else
  if i = 417 then 0x93 else
  raw

def branches1 (i : Nat) (raw : BitVec 8) : BitVec 8 :=
  if i = 67 then 0x6f else
  if i = 69 then 0x16 else
  if i = 71 then 0xe else
  if i = 73 then 0xe else
  if i = 100 then 0x79 else
  if i = 101 then 0xed else
  if i = 116 then 0x79 else
  if i = 117 then 0xe5 else
  if i = 315 then 0xc5 else
  if i = 320 then 0xb9 else
  if i = 341 then 0xe6 else
  if i = 343 then 0x4 else
  if i = 377 then 0xe7 else
  if i = 381 then 0xf5 else
  if i = 387 then 0xf6 else
  if i = 396 then 0xf5 else
  if i = 397 then 0xf3 else
  if i = 405 then 0xe3 else
  if i = 411 then 0x93 else
  raw

def fixedByte (pr : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage pr).size then (rawImage pr)[i].toBitVec else 0
  match pr with
  | .mainnet => branches0 i raw
  | .minimal => branches1 i raw

open Lantern.RISCV64.lantern_get_seed (callUpper callLower)

def callByte (d : Addr) (i : Nat) :=
  if i < 4 then (callUpper d).extractLsb' (8 * i) 8
  else (callLower d).extractLsb' (8 * (i-4)) 8

def linkedByte (pr : Preset) (c : Calls) (i : Nat) : BitVec 8 :=
  if seedSite pr ≤ i ∧ i < seedSite pr + 8 then callByte c.seed (i-seedSite pr)
  else if keySite pr ≤ i ∧ i < keySite pr + 8 then callByte c.key (i-keySite pr)
  else if findSite pr ≤ i ∧ i < findSite pr + 8 then callByte c.find (i-findSite pr)
  else fixedByte pr i

variable {pr : Preset} {c : Calls}
abbrev half (pr : Preset) (c : Calls) (offset : Nat) := halfAt (linkedByte pr c) offset
abbrev word (pr : Preset) (c : Calls) (offset : Nat) := wordAt (linkedByte pr c) offset

abbrev Dec16 (pr : Preset) (c : Calls) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr c o)).run m = .ok i m

abbrev Dec32 (pr : Preset) (c : Calls) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr c o)).run m = .ok i m

def BytesLoaded (pr : Preset) (c : Calls) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < (length pr), m (b + addr j) = linkedByte pr c j

def fetchExtent : Preset → Nat
  | .mainnet => 484
  | .minimal => 476

theorem extendsBody (pr : Preset) : length pr ≤ fetchExtent pr := by
  cases pr <;> decide

structure Placed (pr : Preset) (c : Calls) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b (fetchExtent pr)
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr c b m
  mapped : ∀ q, Within b.toNat (fetchExtent pr) q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr c base m) {off : Nat} (ho : off + 2 ≤ (length pr)) :
    readValue m (base + addr off) 2 = half pr c off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr c base m) {off : Nat} (ho : off + 4 ≤ (length pr)) :
    readValue m (base + addr off) 4 = word pr c off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr c canRead base m) {off : Nat} (ho : off < (fetchExtent pr)) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr c canRead base m) {off n : Nat} (hn : off + n ≤ (fetchExtent pr)) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr c canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ (length pr))
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half pr c off) = false) (decode : Dec32 pr c m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have bound := extendsBody pr
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (by omega)
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire


theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr c canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ length pr)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ fetchExtent pr ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half pr c off) = true) (decode : Dec16 pr c m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have bound := extendsBody pr
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro ha
    apply (hpc ▸ hpl.window.offset ?_)
    rcases hroom with h | h
    · exact h
    · have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at ha
      rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
        beq_iff_eq] at ha
      exact (hn (by exact_mod_cast ha)).elim
  exact stepScalar_rvc m m' s agree b hpc2 win2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun align => hpc ▸ fetchSpan hpl (by
      rcases hroom with h | h
      · exact h
      · have hw := win4 align
        have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at align
        rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, beq_iff_eq] at align
        exact (hn (by exact_mod_cast align)).elim))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
