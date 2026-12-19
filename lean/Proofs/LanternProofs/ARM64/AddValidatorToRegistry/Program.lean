import LanternProofs.ARM64.lantern_get_validator_from_deposit.Equal
import LanternModels.ARM64.lantern_add_validator_to_registryImage
import LanternProofs.AddValidatorToRegistry.Profile
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_add_validator_to_registry

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


def words : Profile → Array (BitVec 32)
  | .mainPhase => words0
  | .mainAltair => words1
  | .mainBellatrix => words2
  | .mainElectra => words3
  | .mainGloas => words4
  | .miniPhase => words5
  | .miniAltair => words6
  | .miniBellatrix => words7
  | .miniElectra => words8
  | .miniGloas => words9

theorem size (pr : Profile) : (words pr).size = 109 := by cases pr <;> rfl

def ops (pr : Profile) : Array Instr :=
  #[movZ 4 (match pr with | .mainPhase => 296 | .mainAltair => 296 | .mainBellatrix => 296 | .mainElectra => 296 | .mainGloas => 296 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392),
    .moveWide .W64 .MOVK (r 4) (match pr with | .mainPhase => 8 | .mainAltair => 8 | .mainBellatrix => 8 | .mainElectra => 8 | .mainGloas => 8 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16,
    .addSubShift .W64 .ADD (r 4) (r 0) (r 4) .LSL 0,
    field 5 4 8,
    .bitfield .W64 .UBFM (r 6) (r 5) (match pr with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) 63,
    .cbz .W64 true (r 6) (408),
    field 7 4 0,
    field 8 4 16,
    .addSubShift .W64 .SUB (r 6) (r 8) (r 7) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 7 63,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0,
    .bCond .CS (384),
    movZ 9 (match pr with | .mainPhase => 328 | .mainAltair => 328 | .mainBellatrix => 328 | .mainElectra => 328 | .mainGloas => 328 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984),
    .moveWide .W64 .MOVK (r 9) (match pr with | .mainPhase => 41 | .mainAltair => 41 | .mainBellatrix => 41 | .mainElectra => 41 | .mainGloas => 41 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16,
    .addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0,
    field 10 9 0,
    .addSubShift .W64 .SUB (r 6) (r 10) (r 8) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0,
    .bCond .CS (352),
    immOp .ADD 11 5 0x1,
    movZ 6 (match pr with | .mainPhase => 0 | .mainAltair => 1 | .mainBellatrix => 1 | .mainElectra => 1 | .mainGloas => 1 | .miniPhase => 0 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1),
    .cbz .W64 false (r 6) 120,
    field 12 9 16,
    .addSubShift .W64 .SUB (r 6) (r 12) (r 10) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0,
    .bCond .CS (324),
    field 13 9 160,
    .addSubShift .W64 .SUB (r 6) (r 13) (r 12) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0,
    .bCond .CS (308),
    movZ 6 (match pr with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 49752 | .mainElectra => 49752 | .mainGloas => 49800 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 10328 | .miniElectra => 10328 | .miniGloas => 10376),
    .moveWide .W64 .MOVK (r 6) (match pr with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 41 | .mainElectra => 41 | .mainGloas => 41 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16,
    .addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0,
    field 6 6 0,
    .addSubShift .W64 .SUB (r 6) (r 6) (r 13) .LSL 0,
    .bitfield .W64 .UBFM (r 6) (r 6) 3 63,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0,
    .bCond .CS (276),
    .addSubShift .W64 .ADD (r 10) (r 0) (r 10) .LSL 0,
    .addSubShift .W64 .ADD (r 10) (r 10) (r 5) .LSL 0,
    .str .B8 .xzr (.Offset (r 10) 0),
    store 11 9 8,
    .addSubShift .W64 .ADD (r 12) (r 0) (r 12) .LSL 0,
    .addSubShift .W64 .ADD (r 12) (r 12) (r 5) .LSL 0,
    .str .B8 .xzr (.Offset (r 12) 0),
    store 11 9 24,
    .bitfield .W64 .UBFM (r 6) (r 5) 61 60,
    .addSubShift .W64 .ADD (r 13) (r 0) (r 13) .LSL 0,
    .addSubShift .W64 .ADD (r 13) (r 13) (r 6) .LSL 0,
    .str .X64 .xzr (.Offset (r 13) 0),
    store 11 9 168,
    .bitfield .W64 .UBFM (r 6) (r 5) 61 60,
    .addSubShift .W64 .ADD (r 8) (r 0) (r 8) .LSL 0,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 6) .LSL 0,
    field 6 3 0,
    store 6 8 0,
    store 11 4 24,
    .bitfield .W64 .UBFM (r 6) (r 5) 57 56,
    .addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0,
    .addSubShift .W64 .ADD (r 7) (r 7) (r 6) .LSL 0,
    store 11 4 8,
    .logicalShift .W64 .ORR (r 0) .xzr (r 1) .LSL 0,
    .logicalShift .W64 .ORR (r 1) .xzr (r 2) .LSL 0,
    .logicalShift .W64 .ORR (r 2) .xzr (r 3) .LSL 0,
    .logicalShift .W64 .ORR (r 3) .xzr (r 7) .LSL 0,
    lantern_get_validator_from_deposit.instruction (newCap pr) 0,
    lantern_get_validator_from_deposit.instruction (newCap pr) 1,
    lantern_get_validator_from_deposit.instruction (newCap pr) 2,
    lantern_get_validator_from_deposit.instruction (newCap pr) 3,
    lantern_get_validator_from_deposit.instruction (newCap pr) 4,
    lantern_get_validator_from_deposit.instruction (newCap pr) 5,
    lantern_get_validator_from_deposit.instruction (newCap pr) 6,
    lantern_get_validator_from_deposit.instruction (newCap pr) 7,
    lantern_get_validator_from_deposit.instruction (newCap pr) 8,
    lantern_get_validator_from_deposit.instruction (newCap pr) 9,
    lantern_get_validator_from_deposit.instruction (newCap pr) 10,
    lantern_get_validator_from_deposit.instruction (newCap pr) 11,
    lantern_get_validator_from_deposit.instruction (newCap pr) 12,
    lantern_get_validator_from_deposit.instruction (newCap pr) 13,
    lantern_get_validator_from_deposit.instruction (newCap pr) 14,
    lantern_get_validator_from_deposit.instruction (newCap pr) 15,
    lantern_get_validator_from_deposit.instruction (newCap pr) 16,
    lantern_get_validator_from_deposit.instruction (newCap pr) 17,
    lantern_get_validator_from_deposit.instruction (newCap pr) 18,
    lantern_get_validator_from_deposit.instruction (newCap pr) 19,
    lantern_get_validator_from_deposit.instruction (newCap pr) 20,
    lantern_get_validator_from_deposit.instruction (newCap pr) 21,
    lantern_get_validator_from_deposit.instruction (newCap pr) 22,
    lantern_get_validator_from_deposit.instruction (newCap pr) 23,
    lantern_get_validator_from_deposit.instruction (newCap pr) 24,
    lantern_get_validator_from_deposit.instruction (newCap pr) 25,
    lantern_get_validator_from_deposit.instruction (newCap pr) 26,
    lantern_get_validator_from_deposit.instruction (newCap pr) 27,
    lantern_get_validator_from_deposit.instruction (newCap pr) 28,
    lantern_get_validator_from_deposit.instruction (newCap pr) 29,
    lantern_get_validator_from_deposit.instruction (newCap pr) 30,
    lantern_get_validator_from_deposit.instruction (newCap pr) 31,
    lantern_get_validator_from_deposit.instruction (newCap pr) 32,
    lantern_get_validator_from_deposit.instruction (newCap pr) 33,
    lantern_get_validator_from_deposit.instruction (newCap pr) 34,
    lantern_get_validator_from_deposit.instruction (newCap pr) 35,
    lantern_get_validator_from_deposit.instruction (newCap pr) 36,
    lantern_get_validator_from_deposit.instruction (newCap pr) 37,
    lantern_get_validator_from_deposit.instruction (newCap pr) 38,
    lantern_get_validator_from_deposit.instruction (newCap pr) 39,
    lantern_get_validator_from_deposit.instruction (newCap pr) 40,
    movZ 0 0x1,
    retInst]

theorem decoded (pr : Profile) (i : Fin 109) :
    decode ((words pr)[i.val]'(by rw [size]; exact i.isLt)) =
      some (ops pr)[i.val]! := by
  cases pr <;> decide +revert

end Lantern.Proofs.ARM64.AddValidatorToRegistry
