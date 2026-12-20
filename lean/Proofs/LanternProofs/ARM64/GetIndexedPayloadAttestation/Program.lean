import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_get_indexed_payload_attestationImage
import LanternReference.GetIndexedPayloadAttestation
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_indexed_payload_attestation

set_option maxRecDepth 16000
set_option maxHeartbeats 2100000


def words : Preset → Array (BitVec 32)
  | .mainnet => words0.setIfInBounds 59 0x17fff4ed
  | .minimal => words1.setIfInBounds 59 0x17fff52d

theorem relocations : relocations0 = [⟨236,"lantern_sort_u64","call"⟩] ∧
    relocations1 = relocations0 := by decide

theorem size (pr : Preset) : (words pr).size = 64 := by cases pr <;> rfl

def ops (pr : Preset) : Array Instr :=
  #[field 4 3 0,
    movZ 5 (if pr = .mainnet then 4264 else 296),
    .addSubShift .W64 .SUBS .xzr (r 4) (r 5) .LSL 0,
    .bCond .CC 228,
    field 4 1 (if pr = .mainnet then 96 else 40),
    field 5 0 48,
    field 6 2 112,
    .bitfield .W64 .UBFM (r 7) (r 4) (if pr = .mainnet then 5 else 3) 63,
    .bitfield .W64 .UBFM (r 5) (r 5) (if pr = .mainnet then 5 else 3) 63,
    .addSubShift .W64 .SUBS .xzr (r 7) (r 6) .LSL 0,
    .bCond .CC 208,
    immOp .ADD 7 7 0x1,
    .addSubShift .W64 .SUB (r 7) (r 7) (r 5) .LSL 0,
    .addSubImm .W64 .SUBS .xzr (r 7) 0x3 false,
    .bCond .CS 192,
    .bitfield .W64 .UBFM (r 7) (r 7) (if pr = .mainnet then 59 else 61) (if pr = .mainnet then 58 else 60),
    .logicalImm .W64 .AND (r 4) (r 4) (if pr = .mainnet then 31 else 7),
    .addSubShift .W64 .ADD (r 7) (r 7) (r 4) .LSL 0,
    .bitfield .W64 .UBFM (r 7) (r 7) (if pr = .mainnet then 52 else 57) (if pr = .mainnet then 51 else 56),
    movZ 5 (if pr = .mainnet then 55104 else 11592),
    .moveWide .W64 .MOVK (r 5) (if pr = .mainnet then 41 else 0) 16,
    .addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0,
    .addSubShift .W64 .ADD (r 5) (r 5) (r 7) .LSL 0,
    .logicalShift .W64 .ORR (r 0) .xzr (r 5) .LSL 0,
    immOp .ADD 2 3 0xa8,
    movZ 6 (if pr = .mainnet then 8 else 1),
    field 4 1 0,
    movZ 5 (if pr = .mainnet then 64 else 16),
    .logicalImm .W64 .AND (r 7) (r 4) 1,
    .cbz .W64 false (r 7) 16,
    field 7 0 0,
    store 7 2 0,
    immOp .ADD 2 2 0x8,
    immOp .ADD 0 0 0x8,
    .bitfield .W64 .UBFM (r 4) (r 4) 1 63,
    immOp .SUB 5 5 0x1,
    .cbz .W64 true (r 5) (-32),
    immOp .ADD 1 1 0x8,
    immOp .SUB 6 6 0x1,
    .cbz .W64 true (r 6) (-52),
    movZ 8 0xa8,
    store 8 3 8,
    immOp .ADD 0 3 0xa8,
    .addSubShift .W64 .SUB (r 2) (r 2) (r 0) .LSL 0,
    .bitfield .W64 .UBFM (r 2) (r 2) 3 63,
    store 2 3 16,
    immOp .ADD 2 3 0x18,
    movZ 6 0x6,
    field 4 1 0,
    field 5 1 8,
    field 7 1 16,
    store 4 2 0,
    store 5 2 8,
    store 7 2 16,
    immOp .ADD 1 1 0x18,
    immOp .ADD 2 2 0x18,
    immOp .SUB 6 6 0x1,
    .cbz .W64 true (r 6) (-36),
    immOp .ADD 1 3 0x10,
    .b (if pr = .mainnet then -11340 else -11084),
    movZ 0 0x1,
    retInst,
    movZ 0 0x47,
    retInst]

theorem decoded (pr : Preset) (i : Fin 64) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
