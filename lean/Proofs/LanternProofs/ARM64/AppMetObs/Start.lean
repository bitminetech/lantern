import LanternProofs.ARM64.AppMetObs.Frame
namespace Lantern.ARM64.AppMetObs

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem writeRegSame (s : State) (d : Nat) (hd : d < 31) (val : BitVec 64) :
    value (s.writeReg64 (r d) val) d = val := by
  exact putValue _ _ _ (by omega)

theorem writeRegOther (s : State) (d k : Nat) (val : BitVec 64) (hd : d < 32)
    (hk : k < 32) (ne : k ≠ d) : value (s.writeReg64 (r d) val) k = value s k :=
  putOther _ _ _ _ hd hk ne

end Lantern.ARM64.AppMetObs
