import LanternProofs.RISCV64.NodeServing
import LanternReference.NodeEntryServing
import LanternModels.RISCV64.lantern_node_entry_servingImage
import LanternProofs.RISCV64.ValidatorReward.Witness

namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if 16 ≤ i ∧ i < 20 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord hi).extractLsb' (8 * (i - 16)) 8
  else if 20 ≤ i ∧ i < 24 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord lo).extractLsb' (8 * (i - 20)) 8
  else if 30 ≤ i ∧ i < 34 then (0x00029b63#32).extractLsb' (8 * (i - 30)) 8
  else if 44 ≤ i ∧ i < 48 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord hi).extractLsb' (8 * (i - 44)) 8
  else if 48 ≤ i ∧ i < 52 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord (lo - 28#12)).extractLsb' (8 * (i - 48)) 8
  else if h : i < lantern_node_entry_serving.bytes0.size then lantern_node_entry_serving.bytes0[i].toBitVec else 0#8

end Lantern.Proofs.RISCV64.NodeEntryServing
