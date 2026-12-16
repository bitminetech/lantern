import LanternProofs.RISCV64.RootLookup
import LanternReference.SeenAddBlock
import LanternModels.RISCV64.lantern_seen_add_blockImage
import LanternProofs.RISCV64.ValidatorReward.Witness

namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if 80 ≤ i ∧ i < 84 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord hi).extractLsb' (8 * (i - 80)) 8
  else if 84 ≤ i ∧ i < 88 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord lo).extractLsb' (8 * (i - 84)) 8
  else if 96 ≤ i ∧ i < 100 then (0x00728863#32).extractLsb' (8 * (i - 96)) 8
  else if 112 ≤ i ∧ i < 114 then (0xe939#16).extractLsb' (8 * (i - 112)) 8
  else if 148 ≤ i ∧ i < 152 then (0x04737163#32).extractLsb' (8 * (i - 148)) 8
  else if h : i < lantern_seen_add_block.bytes0.size then lantern_seen_add_block.bytes0[i].toBitVec else 0#8

end Lantern.Proofs.RISCV64.SeenAddBlock
