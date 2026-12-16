import LanternProofs.RISCV64.DbFind
import LanternReference.DbFindRoot
import LanternModels.RISCV64.lantern_db_find_rootImage
import LanternProofs.RISCV64.ValidatorReward.Witness

namespace Lantern.Proofs.RISCV64.DbFindRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.DbFindRoot

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if 8 ≤ i ∧ i < 12 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord hi).extractLsb' (8 * (i - 8)) 8
  else if 12 ≤ i ∧ i < 16 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord lo).extractLsb' (8 * (i - 12)) 8
  else if 24 ≤ i ∧ i < 28 then (0x00550663#32).extractLsb' (8 * (i - 24)) 8
  else if h : i < lantern_db_find_root.bytes0.size then lantern_db_find_root.bytes0[i].toBitVec else 0#8

end Lantern.Proofs.RISCV64.DbFindRoot
