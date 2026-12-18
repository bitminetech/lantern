import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternProofs.RISCV64.StateCopySize.Steps
import LanternProofs.RISCV64.SeenIndex.Store
import LanternProofs.RISCV64.lantern_compute_fork_data_root.Equal
import LanternProofs.ChurnUpdate
import LanternModels.RISCV64.lantern_compute_consolidation_epoch_and_update_churnImage

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
abbrev high : instruction := .Make_instruction_U (.UTYPE (0,.Regidx 1,.AUIPC))
abbrev cpuStep := ForkDataRoot.cpuStep
abbrev event := ForkDataRoot.event
def rawImage : Preset → Bool → ByteArray
  | .mainnet,false => lantern_compute_consolidation_epoch_and_update_churn.bytes0
  | .mainnet,true => lantern_compute_consolidation_epoch_and_update_churn.bytes1
  | .minimal,false => lantern_compute_consolidation_epoch_and_update_churn.bytes2
  | .minimal,true => lantern_compute_consolidation_epoch_and_update_churn.bytes3

theorem reloc0 : lantern_compute_consolidation_epoch_and_update_churn.relocations0 = [
  ⟨0x24, "lantern_get_consolidation_churn_limit", "R_RISCV_CALL_PLT"⟩,
  ⟨0x30, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x78", "R_RISCV_BRANCH"⟩,
  ⟨0x74, ".local+0x7c", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xdc", "R_RISCV_BRANCH"⟩
] := by decide
theorem reloc1 : lantern_compute_consolidation_epoch_and_update_churn.relocations1 = [
  ⟨0x24, "lantern_get_consolidation_churn_limit", "R_RISCV_CALL_PLT"⟩,
  ⟨0x30, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x78", "R_RISCV_BRANCH"⟩,
  ⟨0x74, ".local+0x7c", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xdc", "R_RISCV_BRANCH"⟩
] := by decide
theorem reloc2 : lantern_compute_consolidation_epoch_and_update_churn.relocations2 = [
  ⟨0x24, "lantern_get_consolidation_churn_limit", "R_RISCV_CALL_PLT"⟩,
  ⟨0x30, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x78", "R_RISCV_BRANCH"⟩,
  ⟨0x74, ".local+0x7c", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xdc", "R_RISCV_BRANCH"⟩
] := by decide
theorem reloc3 : lantern_compute_consolidation_epoch_and_update_churn.relocations3 = [
  ⟨0x24, "lantern_get_consolidation_churn_limit", "R_RISCV_CALL_PLT"⟩,
  ⟨0x30, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x78", "R_RISCV_BRANCH"⟩,
  ⟨0x74, ".local+0x7c", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0xb8", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x98, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xb0, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0xd0, ".local+0xdc", "R_RISCV_BRANCH"⟩
] := by decide

structure Mode where
  preset : Preset
  later : Bool

theorem bodySize (pr : Mode) : (rawImage pr.preset pr.later).size = 236 := by
  rcases pr with ⟨p,l⟩
  cases p <;> cases l <;> decide

abbrev sd (rs base : Reg) (o : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (o,.Regidx rs,.Regidx base,8))
theorem extM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

abbrev mulhi : instruction :=
  .Make_instruction_M (.MUL (.Regidx 12,.Regidx 6,.Regidx 28,lantern_store_size.mulhuOp))
abbrev mullo : instruction :=
  .Make_instruction_M (.MUL (.Regidx 12,.Regidx 6,.Regidx 7,lantern_store_size.mulOp))
abbrev quotient : instruction :=
  .Make_instruction_D (.DIV (.Regidx 12,.Regidx 6,.Regidx 6,true))
abbrev invoke (pr : Mode) : instruction :=
  .Make_instruction_J (.JALR ((if pr.later then 204 else 204),.Regidx 1,.Regidx 1))
abbrev upper (pr : Mode) : instruction :=
  .Make_instruction_U (.UTYPE ((if pr.preset = .mainnet then 0x29c else 3),.Regidx 5,.LUI))
abbrev lower (pr : Mode) : BitVec 12 :=
  if pr.preset = .mainnet then (if pr.later then 0x2b8 else 0x2a8)
  else (if pr.later then 0x8b8 else 0x8a8)

def linkedByte (pr : Mode) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage pr.preset pr.later).size then (rawImage pr.preset pr.later)[i].toBitVec else 0
  if i = 42 then 0xc0 else
  if i = 43 then (if pr.later then 0x0c else 0x0c) else
  if i = 49 then 0x8 else
  if i = 51 then 0xa else
  if i = 57 then 0x1e else
  if i = 59 then 0x8 else
  if i = 109 then 0xf6 else
  if i = 117 then 0x4 else
  if i = 125 then 0x7e else
  if i = 127 then 0x2 else
  if i = 129 then 0xa else
  if i = 131 then 0x4 else
  if i = 153 then 0xee else
  if i = 155 then 0x2 else
  if i = 169 then 0x16 else
  if i = 171 then 0x2 else
  if i = 177 then 0x62 else
  if i = 179 then 0x3 else
  if i = 209 then 0x6 else
  raw

variable {pr : Mode}
abbrev half (pr : Mode) (offset : Nat) := halfAt (linkedByte pr) offset
abbrev word (pr : Mode) (offset : Nat) := wordAt (linkedByte pr) offset

abbrev Dec16 (pr : Mode) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half pr o)).run m = .ok i m

abbrev Dec32 (pr : Mode) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word pr o)).run m = .ok i m

def BytesLoaded (pr : Mode) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 236, m (b + addr j) = linkedByte pr j

structure Placed (pr : Mode) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 236
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded pr b m
  mapped : ∀ q, Within b.toNat 236 q → canRead q 1 = true

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 2 ≤ 236) :
    readValue m (base + addr off) 2 = half pr off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded pr base m) {off : Nat} (ho : off + 4 ≤ 236) :
    readValue m (base + addr off) 4 = word pr off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off : Nat} (ho : off < 236) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed pr canRead base m) {off n : Nat} (hn : off + n ≤ 236) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 236)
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

end Lantern.Proofs.RISCV64.ConsolidationUpdate
